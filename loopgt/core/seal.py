"""Sealing: making a specification immutable without a human review.

Review units
============

A *unit* is a set of files that is reviewed and made immutable as a whole:

* a **setup** unit, named ``<domain>``: the manifest, ``Setup.lean``,
  ``Statements.lean``, the certificate checkers and their fixtures;
* a **claim** unit, named ``<domain>:<claim>``: one research statement, in
  ``domains/<domain>/claims/<claim>.json`` and
  ``lean/.../<Domain>/Claims/<Claim>.lean``. The claim name is also the id
  of its result directory ``results/<claim>/``;
* a **challenge** unit, named ``<domain>@<question>``: one open question
  stated in Lean, in ``domains/<domain>/challenges/<question>.json`` and
  ``lean/.../<Domain>/Challenges/<Question>.lean``, and, when the JSON file
  declares a calibration, the statements of that calibration in
  ``lean/.../<Domain>/Challenges/<Question>/Calibration.lean``
  (``challenges``). A challenge sealed before calibrations existed keeps its
  two files and its level, but is not calibrated (``uncalibrated``).

Review levels
=============

Every unit is at exactly one level, and nothing an agent writes inside the
unit can raise it:

    draft   not protected: its files may still change
    agent   sealed after an agent review and automatic checks; no human
            has compared it with the source
    human   listed in ``FROZEN`` and locked by a human

A result takes the lowest level among its domain's Setup, its claim and
every unit that the claim's statement file imports, at any depth: Setups,
challenges and the statement files of other claims (``result_level``). A
module of the library that belongs to no unit counts as a draft; the Core and
modules outside the library, such as Mathlib, do not lower it. The ledger,
``levels`` and the site show that level, and the ledger refuses ``accepted``
below ``human``, so results of the two kinds are never mixed
(``docs/review_modes.md``).

What a seal guarantees
======================

``seal`` contains no LLM. It refuses unless all of the following hold:

1.  The unit is a draft and all its files exist.
2.  For a Setup: the manifest has a non-emptiness target and a calibration
    target, and the checkers pass their valid and forged fixtures. For a
    claim or a challenge: its domain's Setup is already sealed or frozen,
    and a challenge's JSON file has the form of ``challenges``, with a
    calibration of every kind that it needs.
3.  A completed run of the reviewing role recorded the hashes of the unit's
    files when it started, and the files still have exactly those hashes.
    The reviewer therefore saw the bytes that are being sealed.
4.  The review file ends with ``VERDICT: APPROVE``.
5.  The domain's Lean module builds, and so do a challenge's own module and
    its calibration's (unless skipped explicitly).
6.  For a challenge, unless the build is skipped: the audit proves every
    target of its calibration from the three standard axioms alone
    (``lean_audit``), on a tree that holds the same files of the challenge
    and of its calibration's proofs. The seal records each theorem with its
    axioms under ``calibration``; a seal without it, made with the build
    skipped, leaves the challenge uncalibrated.

After that, the unit's files are protected like frozen files: every run
treats them as read-only and is voided if they change, and every audit
checks their hashes. Seals are append-only with respect to a trusted git
revision (``freeze.check_against_ref``).

A seal does not say that the Setup matches the source. Only a human review
says that. It says that an independent agent approved exactly these bytes
and that they cannot change afterwards.

Derived seals
=============

A solution (``solutions``) is a claim whose statement is generated from a
sealed or frozen challenge: it says nothing that the challenge's review has
not seen. ``seal_derived`` seals one without a review run, and with no LLM,
after conditions 1 and 2 above and these:

*   the claim's files are exactly what ``solutions.files`` writes for it, and
    its challenge, in the same domain, is sealed or frozen and calibrated
    (``uncalibrated``), and so is the conjecture that a reduction assumes;
*   the audit still proves the calibration of each of these challenges, on
    the same tree as the solution;
*   the audit proves its theorem from the three standard axioms alone, on a
    tree that holds the same files of the claim, its proof's folder
    included; or, for a solution that gives a certificate, the certificate
    names the side's type and the solution's value, and its checker
    accepts it (``certificates.verify_file``).

Its entry in ``sealed.lock`` has no ``review``; it records the challenge,
the side and the value under ``derived``, and the theorem and its axioms or
the certificate. A certificate belongs to its solution's claim unit, so the
seal protects it too. The level of the claim is ``agent``, like that of any
seal.
"""

import dataclasses
import datetime
import json
import pathlib
import re

from loopgt.core import certificates
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import solutions

SETUP = 'setup'
CLAIM = 'claim'
CHALLENGE = 'challenge'

DRAFT = 'draft'
AGENT = 'agent'
HUMAN = 'human'
LEVELS = (DRAFT, AGENT, HUMAN)  # In ascending order of trust.
# The library's own Lean modules; Mathlib and the rest are outside it.
_LIBRARY = 'LoopGT'
# The Core, which a human froze: it lowers no level (``statement_levels``).
_CORE = f'{_LIBRARY}.Core'
# An import command in the header of a Lean file.
_IMPORT = re.compile(r'(?:(?:public|private|meta)\s+)*import\s+(.+)')

SETUP_REVIEWER_ROLE = 'setup_reviewer'
CLAIM_REVIEWER_ROLE = 'reviewer'
SETUP_REVIEW_FILE = 'setup_review_agent.md'
CLAIM_REVIEW_FILE = 'review.md'
# Next to the challenge's JSON file: ``<question>_review_agent.md``.
CHALLENGE_REVIEW_SUFFIX = '_review_agent.md'

_VERDICT_PREFIX = 'VERDICT:'
APPROVE = 'APPROVE'
REVISE = 'REVISE'

_RUN_RECORD = 'run.json'
_LOG_TAIL = 2000


class SealError(RuntimeError):
    """A unit cannot be sealed. The message says which condition failed."""


@dataclasses.dataclass(frozen=True)
class Unit:
    """A review unit.

    Attributes:
        name: ``<domain>``, ``<domain>:<claim>`` or ``<domain>@<question>``.
        kind: ``setup``, ``claim`` or ``challenge``.
        domain: The domain pack the unit belongs to.
        claim: The claim name, or None for a setup or challenge unit.
        question: The question's id, for a challenge unit; otherwise None.
    """
    name: str
    kind: str
    domain: str
    claim: str | None = None
    question: str | None = None

    @property
    def reviewer_role(self) -> str:
        """The role whose approval the unit needs."""
        return CLAIM_REVIEWER_ROLE if self.kind == CLAIM else (
            SETUP_REVIEWER_ROLE)


def parse_unit(name: str) -> Unit:
    """Parses a unit name.

    Args:
        name: ``<domain>``, ``<domain>:<claim>`` or ``<domain>@<question>``,
            all in snake_case.

    Returns:
        The unit.

    Raises:
        SealError: If the name is malformed.
    """
    malformed = SealError(f'"{name}" is not a unit name: use <domain>, '
                          '<domain>:<claim> or <domain>@<question>')
    if '@' in name:
        domain, _, question = name.partition('@')
        if not domains.is_valid_name(domain) or (
                not challenges.is_valid_question(question)):
            raise malformed
        return Unit(name=name, kind=CHALLENGE, domain=domain, question=question)
    domain, _, claim = name.partition(':')
    if not domains.is_valid_name(domain) or (':' in name and
                                             not domains.is_valid_name(claim)):
        raise malformed
    if claim:
        return Unit(name=name, kind=CLAIM, domain=domain, claim=claim)
    return Unit(name=name, kind=SETUP, domain=domain)


def camel_case(name: str) -> str:
    """Converts a snake_case name to a Lean module name component.

    A copy of ``scaffold.camel_case``: this module is frozen, so it imports no
    module that is not.
    """
    return ''.join(part.capitalize() for part in name.split('_'))


def required_files(root: pathlib.Path, unit: Unit) -> list[str]:
    """Lists the files a unit must have, relative to the root.

    Args:
        root: Repository root.
        unit: The unit.

    Returns:
        The required paths, whether or not they exist.

    Raises:
        domains.DomainError: If the unit's domain cannot be loaded.
    """
    domain = domains.load(root, unit.domain)
    pack = f'{paths.DOMAINS_DIR}/{unit.domain}'
    if unit.kind == SETUP:
        return [
            f'{pack}/{domains.MANIFEST_NAME}',
            f'{domain.lean_dir}/Setup.lean',
            f'{domain.lean_dir}/Statements.lean',
        ]
    if unit.kind == CHALLENGE:
        found = [
            challenges.json_file(unit.domain, unit.question),
            challenges.lean_file(domain, unit.question),
        ]
        if challenges.declares_calibration(root, unit.domain, unit.question):
            found.append(challenges.calibration_file(domain, unit.question))
        return found
    return [
        f'{pack}/{domains.CLAIMS_DIR}/{unit.claim}.json',
        f'{domain.lean_dir}/Claims/{camel_case(unit.claim)}.lean',
    ]


def unit_files(root: pathlib.Path, unit: Unit) -> list[str]:
    """Lists every file that belongs to a unit.

    For a setup unit this adds the checkers and all fixtures to the required
    files, when they exist, and for a solution that gives a certificate the
    certificate (``solutions``).

    Args:
        root: Repository root.
        unit: The unit.

    Returns:
        Sorted paths relative to the root.

    Raises:
        domains.DomainError: If the unit's domain cannot be loaded.
    """
    files = set(required_files(root, unit))
    if unit.kind == SETUP:
        pack = f'{paths.DOMAINS_DIR}/{unit.domain}'
        if (root / pack / domains.CHECKERS_NAME).is_file():
            files.add(f'{pack}/{domains.CHECKERS_NAME}')
        files.update(
            freeze.expand_entries(root, [f'{pack}/{domains.FIXTURES_DIR}/']))
    if unit.kind == CLAIM:
        try:
            solution = solutions.load(root, unit.domain, unit.claim)
        except solutions.SolutionError:
            solution = None
        if solution is not None and solution.certificate:
            files.add(solution.certificate)
    return sorted(files)


def hashes(root: pathlib.Path, unit: Unit) -> dict[str, str | None]:
    """Returns the sha256 digest of each file of a unit (None if absent)."""
    return {
        name: freeze.digest(root / name) if (root / name).is_file() else None
        for name in unit_files(root, unit)
    }


def _human_locked(root: pathlib.Path) -> set[str]:
    """Returns the files that are both listed in FROZEN and locked."""
    lock_path = root / freeze.LOCK_NAME
    if not lock_path.is_file():
        return set()
    locked = json.loads(lock_path.read_text(encoding='utf-8'))
    listed = freeze.expand_entries(root, freeze.read_entries(root))
    return set(listed) & set(locked)


def level(root: pathlib.Path, unit_name: str) -> str:
    """Returns the review level of a unit.

    Args:
        root: Repository root.
        unit_name: ``<domain>``, ``<domain>:<claim>`` or
            ``<domain>@<question>``.

    Returns:
        ``human`` if every file of the unit is frozen and locked, ``agent``
        if the unit is sealed with exactly its current set of files, and
        ``draft`` otherwise, including when the unit cannot be loaded.
    """
    try:
        unit = parse_unit(unit_name)
        files = unit_files(root, unit)
        seals = freeze.read_seals(root)
    except (SealError, domains.DomainError, ValueError):
        return DRAFT
    if not all((root / name).is_file() for name in files):
        return DRAFT
    if set(files) <= _human_locked(root):
        return HUMAN
    entry = seals.get(unit.name)
    if entry is not None and set(entry.get('files', {})) == set(files):
        return AGENT
    return DRAFT


def module_imports(path: pathlib.Path) -> list[str]:
    """Returns the modules that a Lean file imports.

    Reads the file's header: the ``module`` line, comments and import
    commands (``import``, with any of ``public``, ``private`` and ``meta``
    before it), up to the first line that is none of these. A doc comment
    (``/-!`` or ``/--``) ends the header, as it does for Lean.

    Args:
        path: The Lean file.

    Returns:
        The imported modules, in order; none if the file cannot be read.
    """
    try:
        lines = path.read_text(encoding='utf-8').splitlines()
    except OSError:
        return []
    found = []
    in_comment = False
    for line in lines:
        stripped = line.strip()
        if in_comment:
            in_comment = '-/' not in stripped
            continue
        if stripped.startswith(('/-!', '/--')):
            break  # A doc comment is a command: the header has ended.
        if stripped.startswith('/-'):
            in_comment = '-/' not in stripped[2:]
            continue
        stripped = stripped.split('--', 1)[0].strip()
        if not stripped or stripped == 'module':
            continue
        match = _IMPORT.fullmatch(stripped)
        if match is None:
            break
        found += match.group(1).split()
    return found


def _lean_units(root: pathlib.Path) -> dict[str, str]:
    """Maps the Lean file of every unit to the unit."""
    units = {}
    for name in domains.list_names(root):
        pack = root / paths.DOMAINS_DIR / name
        unit_names = [
            name, *(f'{name}:{claim}' for claim in domains.claim_ids(pack)),
            *(f'{name}@{question}' for question in challenges.ids(pack)
              if challenges.is_valid_question(question))
        ]
        for unit_name in unit_names:
            try:
                files = required_files(root, parse_unit(unit_name))
            except domains.DomainError:
                continue
            for file in files:
                if file.endswith('.lean'):
                    units[file] = unit_name
    return units


def statement_levels(root: pathlib.Path, domain: str,
                     result_id: str) -> dict[str, str]:
    """Returns the levels that a result's specification rests on.

    They are the level of the domain's Setup and, if ``result_id`` names a
    claim of the domain, of that claim and of everything that its statement
    file imports, at any depth:

    * a module of a Setup, of a challenge or of another claim's statement
      file counts with the level of its unit;
    * any other module of the library (``LoopGT``), such as a proof,
      a shared lemma or the library's root, belongs to no unit and counts as
      a draft, and so does a module whose file is missing;
    * the Core, which a human froze, and every module outside the library,
      such as Mathlib, do not count.

    Args:
        root: Repository root.
        domain: The result's domain.
        result_id: The result id, which is also its claim name if it has one.

    Returns:
        The level of each unit, by its name, and of each library module that
        belongs to no unit, by the module's name.
    """
    levels = {domain: level(root, domain)}
    claim = f'{domain}:{result_id}'
    claim_file = (root / paths.DOMAINS_DIR / domain / domains.CLAIMS_DIR /
                  f'{result_id}.json')
    if not claim_file.is_file():
        return levels
    levels[claim] = level(root, claim)
    units = _lean_units(root)
    statement = required_files(root, parse_unit(claim))[1]
    todo = module_imports(root / statement)
    seen = set()
    while todo:
        module = todo.pop(0)
        if module in seen or module == _CORE or not (
                module == _LIBRARY or module.startswith(f'{_LIBRARY}.')):
            continue
        seen.add(module)
        file = f'{paths.LEAN_DIR}/{module.replace(".", "/")}.lean'
        unit = units.get(file)
        if unit is None:
            levels[module] = DRAFT
        else:
            levels[unit] = level(root, unit)
        todo += module_imports(root / file)
    return levels


def result_level(root: pathlib.Path, domain: str, result_id: str) -> str:
    """Returns the review level a result may claim.

    Args:
        root: Repository root.
        domain: The result's domain.
        result_id: The result id, which is also its claim name if it has one.

    Returns:
        The lowest of the levels that its specification rests on
        (``statement_levels``).
    """
    return min(statement_levels(root, domain, result_id).values(),
               key=LEVELS.index)


def review_file(unit: Unit) -> str:
    """Returns where the reviewing role writes its review, from the root."""
    if unit.kind == SETUP:
        return f'{paths.DOMAINS_DIR}/{unit.domain}/{SETUP_REVIEW_FILE}'
    if unit.kind == CHALLENGE:
        return (f'{paths.DOMAINS_DIR}/{unit.domain}/{challenges.DIR}/'
                f'{unit.question}{CHALLENGE_REVIEW_SUFFIX}')
    return f'{paths.RESULTS_DIR}/{unit.claim}/{CLAIM_REVIEW_FILE}'


def verdict(path: pathlib.Path) -> str | None:
    """Reads the verdict of a review file.

    Args:
        path: The review file.

    Returns:
        The word after ``VERDICT:`` on the last non-empty line, for example
        ``APPROVE``, or None if the file is missing or has no verdict line.
    """
    if not path.is_file():
        return None
    lines = [
        line.strip()
        for line in path.read_text(encoding='utf-8').splitlines()
        if line.strip()
    ]
    if not lines or not lines[-1].startswith(_VERDICT_PREFIX):
        return None
    return lines[-1][len(_VERDICT_PREFIX):].strip()


def _review_run(root: pathlib.Path, unit: Unit, run_id: str) -> dict:
    """Loads and validates the run record of the review."""
    record_path = root / paths.RUNS_DIR / run_id / _RUN_RECORD
    try:
        record = json.loads(record_path.read_text(encoding='utf-8'))
    except (OSError, json.JSONDecodeError) as error:
        raise SealError(f'cannot read review run {run_id}: {error}') from error
    if record.get('role') != unit.reviewer_role:
        raise SealError(
            f'run {run_id} played "{record.get("role")}", but {unit.name} '
            f'needs a review by "{unit.reviewer_role}"')
    if record.get('status') != 'completed':
        raise SealError(
            f'review run {run_id} has status "{record.get("status")}"')
    if record.get('reviewed_unit') != unit.name:
        raise SealError(
            f'run {run_id} reviewed "{record.get("reviewed_unit")}", not '
            f'{unit.name}: start the review with --unit {unit.name}')
    return record


def _check_setup(root: pathlib.Path, unit: Unit) -> None:
    domain = domains.load(root, unit.domain)
    kinds = {
        target.kind for target in domain.targets if target.unit == unit.name
    }
    for kind in (domains.NONEMPTY, domains.CALIBRATION):
        if kind not in kinds:
            raise SealError(
                f'{unit.name}: the manifest has no "{kind}" target. A Setup '
                'that no human reviews must prove that its assumptions are '
                'satisfiable and must reproduce a known result')
    problems = certificates.selftest(root, domain)
    if problems:
        raise SealError(f'{unit.name}: checker self-test failed:\n  ' +
                        '\n  '.join(problems))


def _check_build(root: pathlib.Path, unit: Unit,
                 runner: lean_audit.Runner) -> None:
    domain = domains.load(root, unit.domain)
    modules = [domain.lean_module]
    if unit.kind == CHALLENGE:
        modules.append(challenges.module(domain, unit.question))
        if challenges.declares_calibration(root, unit.domain, unit.question):
            modules.append(challenges.calibration_module(domain, unit.question))
    for module in modules:
        try:
            returncode, output = runner(['lake', 'build', module], root)
        except lean_audit.LeanNotFoundError as error:
            raise SealError(
                f'{error} Pass --skip-build to seal without building; the '
                'audit will still build before it accepts any proof') from error
        if returncode != 0:
            raise SealError(f'{unit.name}: `lake build {module}` failed:\n' +
                            output[-_LOG_TAIL:])


def _require_sealable(root: pathlib.Path, unit: Unit) -> None:
    """Checks conditions 1 and 2 of the module docstring."""
    current = level(root, unit.name)
    if current != DRAFT:
        raise SealError(f'{unit.name} is already at level "{current}"')
    missing = [
        name for name in required_files(root, unit)
        if not (root / name).is_file()
    ]
    if missing:
        raise SealError(f'{unit.name}: missing files: {", ".join(missing)}')
    if unit.kind == SETUP:
        _check_setup(root, unit)
        return
    if level(root, unit.domain) == DRAFT:
        raise SealError(
            f'{unit.name}: the Setup of "{unit.domain}" is still a draft. '
            'Seal or freeze the Setup first')
    if unit.kind == CHALLENGE:
        try:
            challenge = challenges.load(root, unit.domain, unit.question)
        except challenges.ChallengeError as error:
            raise SealError(f'{unit.name}: {error}') from error
        named = {
            side.certificate.certificate_type
            for side in challenge.sides.values()
            if side.certificate is not None
        }
        missing = named - set(
            certificates.load_checkers(domains.load(root, unit.domain)))
        if missing:
            raise SealError(f'{unit.name}: the domain checks no certificate of '
                            f'the type {", ".join(sorted(missing))}')
        problems = challenges.calibration_problems(challenge)
        if problems:
            raise SealError('; '.join(problems))


def _write_units(root: pathlib.Path, units: dict[str, dict]) -> None:
    (root / freeze.SEAL_NAME).write_text(
        json.dumps({'units': units}, indent=2, sort_keys=True) + '\n',
        encoding='utf-8')


def _read_units(root: pathlib.Path) -> dict[str, dict]:
    try:
        return freeze.read_seals(root)
    except ValueError as error:
        raise SealError(str(error)) from error


def _calibration_tree(root: pathlib.Path, unit: Unit) -> dict[str, str | None]:
    """Hashes a challenge's files and the files of its calibration's
    proofs."""
    domain = domains.load(root, unit.domain)
    folder = challenges.calibration_proof_dir(domain, unit.question)
    found = hashes(root, unit)
    found.update({
        name: freeze.digest(root / name)
        for name in freeze.expand_entries(root, [folder])
    })
    return found


def _calibration_holds(root: pathlib.Path, unit: Unit,
                       runner: lean_audit.Runner,
                       audit_root: pathlib.Path) -> dict[str, list[str]]:
    """Audits a challenge's calibration (condition 6 of the module
    docstring).

    Returns:
        Each theorem of the calibration with its axioms.

    Raises:
        SealError: If the challenge declares no calibration, ``audit_root``
            holds other files of it, or a target is not proved from the
            standard axioms alone.
    """
    challenge = challenges.load(root, unit.domain, unit.question)
    if challenge.calibration is None:
        raise SealError(f'{unit.name} has no calibration')
    if _calibration_tree(audit_root, unit) != _calibration_tree(root, unit):
        raise SealError(f'{unit.name}: the tree of the audit holds other files '
                        'of the challenge or its calibration than the '
                        'repository')
    try:
        results = lean_audit.audit(audit_root,
                                   domains.load(audit_root, unit.domain),
                                   runner=runner,
                                   unit=unit.name)
    except (lean_audit.FrozenFilesChangedError,
            lean_audit.LeanNotFoundError) as error:
        raise SealError(
            f'{unit.name}: the audit did not run: {error}') from error
    wanted = {target.theorem for target in challenge.calibration}
    proved = {
        result.theorem: list(result.axioms)
        for result in results
        if result.status == lean_audit.PROVED and not result.literature_axioms
    }
    if set(proved) != wanted or len(results) != len(wanted):
        found = ', '.join(f'{result.theorem or "(build)"}: {result.status}'
                          for result in results
                          if result.theorem not in proved) or 'nothing audited'
        raise SealError(f'{unit.name}: the audit does not prove its '
                        f'calibration from the standard axioms alone: {found}')
    return dict(sorted(proved.items()))


def uncalibrated(root: pathlib.Path, unit_name: str) -> str | None:
    """Says why a challenge is not calibrated, or returns None.

    A challenge is calibrated if it is sealed or frozen and declares a
    calibration of every kind it needs, and, if it is sealed, its seal
    records the audit of every target of that calibration (module
    docstring, condition 6). A frozen challenge's calibration is audited by
    CI.

    Args:
        root: Repository root.
        unit_name: ``<domain>@<question>``.

    Returns:
        None if it is calibrated, otherwise why not.
    """
    try:
        unit = parse_unit(unit_name)
    except SealError as error:
        return str(error)
    if unit.kind != CHALLENGE:
        return f'{unit_name} is not a challenge'
    found = level(root, unit_name)
    if found == DRAFT:
        return f'{unit_name} is a draft'
    try:
        challenge = challenges.load(root, unit.domain, unit.question)
    except challenges.ChallengeError as error:
        return str(error)
    problems = challenges.calibration_problems(challenge)
    if problems:
        return problems[0]
    if found == HUMAN:
        return None
    try:
        entry = freeze.read_seals(root).get(unit_name) or {}
    except ValueError as error:
        return str(error)
    recorded = entry.get('calibration')
    if not isinstance(recorded, dict) or set(recorded) != {
            target.theorem for target in challenge.calibration
    }:
        return (f'the seal of {unit_name} records no audit of its '
                'calibration; it was sealed with the build skipped')
    return None


def seal(root: pathlib.Path,
         unit_name: str,
         review_run: str,
         skip_build: bool = False,
         runner: lean_audit.Runner = lean_audit.run_subprocess,
         audit_root: pathlib.Path | None = None) -> dict:
    """Seals a unit after an agent review. Contains no LLM.

    Args:
        root: Repository root.
        unit_name: ``<domain>``, ``<domain>:<claim>`` or
            ``<domain>@<question>``.
        review_run: Id of the completed run in which the reviewing role
            reviewed this unit.
        skip_build: Do not require the domain's Lean module, or a
            challenge's module, to build, and do not audit a challenge's
            calibration, which leaves it uncalibrated.
        runner: Command runner for the build and the audit; tests replace
            it with a fake.
        audit_root: Where a challenge's calibration is audited, for example
            a fresh work tree of the same commit; defaults to ``root``. It
            must hold the same files of the challenge and of its
            calibration's proofs.

    Returns:
        The entry written to ``sealed.lock``.

    Raises:
        SealError: If any condition in the module docstring fails. Nothing
            is written in that case.
        domains.DomainError: If the unit's domain cannot be loaded.
    """
    unit = parse_unit(unit_name)
    _require_sealable(root, unit)
    record = _review_run(root, unit, review_run)
    files = hashes(root, unit)
    if record.get('reviewed_files') != files:
        raise SealError(
            f'{unit.name}: its files changed since review run {review_run} '
            'started. Review the current files again')
    review_path = root / review_file(unit)
    found = verdict(review_path)
    if found != APPROVE:
        raise SealError(
            f'{review_file(unit)} does not end with "{_VERDICT_PREFIX} '
            f'{APPROVE}" (found: {found or "no verdict"})')
    calibration = None
    if not skip_build:
        _check_build(root, unit, runner)
        if unit.kind == CHALLENGE:
            calibration = _calibration_holds(
                root, unit, runner, root if audit_root is None else audit_root)
    entry = {
        'kind':
            unit.kind,
        'domain':
            unit.domain,
        'sealed_at':
            datetime.datetime.now(datetime.timezone.utc
                                 ).isoformat(timespec='seconds'),
        'files':
            files,
        'review': {
            'run_id': review_run,
            'backend': record.get('backend'),
            'model': record.get('model'),
            'endpoint': record.get('endpoint'),
            'file': review_file(unit),
            'sha256': freeze.digest(review_path),
        },
        **({
            'calibration': calibration
        } if calibration is not None else {}),
    }
    units = _read_units(root)
    units[unit.name] = entry
    _write_units(root, units)
    return entry


def _claim_tree(root: pathlib.Path, unit: Unit) -> dict[str, str | None]:
    """Hashes a claim's files and the files of its proof's folder."""
    domain = domains.load(root, unit.domain)
    folder = f'{domain.lean_dir}/Claims/{camel_case(unit.claim)}/'
    found = hashes(root, unit)
    found.update({
        name: freeze.digest(root / name)
        for name in freeze.expand_entries(root, [folder])
    })
    return found


def seal_derived(root: pathlib.Path,
                 unit_name: str,
                 runner: lean_audit.Runner = lean_audit.run_subprocess,
                 audit_root: pathlib.Path | None = None) -> dict:
    """Seals a solution without a review. Contains no LLM.

    Args:
        root: Repository root, whose ``sealed.lock`` gets the seal.
        unit_name: ``<domain>:<claim>``, a solution.
        runner: Command runner for the audit; tests replace it with a fake.
        audit_root: Where the audit runs, for example a fresh work tree of
            the same commit; defaults to ``root``. It must hold the same files
            of the claim, its proof's folder included.

    Returns:
        The entry written to ``sealed.lock``.

    Raises:
        SealError: If a condition of the module docstring, "Derived seals",
            fails. Nothing is written in that case.
        domains.DomainError: If the unit's domain cannot be loaded.
    """
    unit = parse_unit(unit_name)
    if unit.kind != CLAIM:
        raise SealError(f'{unit.name} is not a claim: only a solution is '
                        'sealed without a review')
    _require_sealable(root, unit)
    problems = solutions.check(root, unit.domain, unit.claim)
    if problems:
        raise SealError(f'{unit.name}: ' + '; '.join(problems))
    solution = solutions.load(root, unit.domain, unit.claim)
    where = root if audit_root is None else audit_root
    for challenge in filter(None, (solution.challenge, solution.assumed)):
        if level(root, challenge) == DRAFT:
            raise SealError(f'{unit.name}: the challenge {challenge} is still '
                            'a draft. Seal or freeze it first')
        reason = uncalibrated(root, challenge)
        if reason:
            raise SealError(f'{unit.name}: the challenge {challenge} is not '
                            f'calibrated: {reason}')
        _calibration_holds(root, parse_unit(challenge), runner, where)
    if solution.certificate:
        evidence = _certified(root, unit, solution)
    else:
        evidence = _proved(root, unit, runner,
                           root if audit_root is None else audit_root)
    entry = {
        'kind':
            unit.kind,
        'domain':
            unit.domain,
        'sealed_at':
            datetime.datetime.now(datetime.timezone.utc
                                 ).isoformat(timespec='seconds'),
        'files':
            hashes(root, unit),
        'derived': {
            'challenge': solution.challenge,
            'side': solution.side,
            'value': None if solution.value is None else str(solution.value),
            **({
                'assuming': solution.assuming
            } if solution.assuming else {}),
            **evidence,
        },
    }
    units = _read_units(root)
    units[unit.name] = entry
    _write_units(root, units)
    return entry


def _certified(root: pathlib.Path, unit: Unit,
               solution: solutions.Solution) -> dict:
    """Checks a solution's certificate. Returns what the seal records.

    Raises:
        SealError: If the certificate does not name the side's type and the
            solution's value, or its checker rejects it.
    """
    problems = solutions.certificate_problems(root, solution)
    if problems:
        raise SealError(f'{unit.name}: ' + '; '.join(problems))
    checked = certificates.verify_file(root, root / solution.certificate)
    if not checked.valid:
        raise SealError(f'{unit.name}: the checker rejects '
                        f'{solution.certificate}: {checked.reason}')
    return {'certificate': solution.certificate, 'checked': checked.reason}


def _proved(root: pathlib.Path, unit: Unit, runner: lean_audit.Runner,
            audit_root: pathlib.Path) -> dict:
    """Audits a solution's proof. Returns what the seal records.

    Raises:
        SealError: If the audit does not prove the theorem from the standard
            axioms alone, or ``audit_root`` holds other files of the claim.
    """
    if _claim_tree(audit_root, unit) != _claim_tree(root, unit):
        raise SealError(f'{unit.name}: the tree of the audit holds other files '
                        'of the claim than the repository')
    theorem = (f'{solutions.namespace(unit.domain, unit.claim)}.'
               f'{solutions.THEOREM}')
    try:
        results = lean_audit.audit(audit_root,
                                   domains.load(audit_root, unit.domain),
                                   only=theorem,
                                   runner=runner)
    except (lean_audit.FrozenFilesChangedError,
            lean_audit.LeanNotFoundError) as error:
        raise SealError(
            f'{unit.name}: the audit did not run: {error}') from error
    proved = [
        result for result in results if result.theorem == theorem and
        result.status == lean_audit.PROVED and not result.literature_axioms
    ]
    if len(results) != 1 or len(proved) != 1:
        found = ', '.join(f'{result.theorem or "(build)"}: {result.status}'
                          for result in results) or 'nothing audited'
        raise SealError(f'{unit.name}: the audit does not prove {theorem} '
                        f'from the standard axioms alone: {found}')
    return {'theorem': theorem, 'axioms': list(proved[0].axioms)}


def unseal(root: pathlib.Path, unit_name: str) -> None:
    """Removes a seal. Human only.

    A human does this to correct a sealed unit, typically while reviewing it
    in order to freeze it. Every proof audited against the old seal must be
    audited again.

    Args:
        root: Repository root.
        unit_name: The sealed unit.

    Raises:
        SealError: If the unit is not sealed.
    """
    units = _read_units(root)
    if unit_name not in units:
        raise SealError(f'{unit_name} is not sealed')
    del units[unit_name]
    _write_units(root, units)
