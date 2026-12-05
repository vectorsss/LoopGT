"""Sealing: making a specification immutable without a human review.

A seal locks the content of a review unit (``units``) after an agent review,
in ``sealed.lock`` (``freeze``), and evidence about that content is recorded
beside it (``attestations``). The units, their files, what they rest on and
their levels are ``units``'s; this module names them as its own.

What a seal guarantees
======================

``seal`` contains no LLM. It refuses unless all of the following hold:

1.  The unit has no seal, is a draft and all its files exist.
2.  For a Setup: the manifest has a non-emptiness target and a calibration
    target, and the checkers pass their valid and forged fixtures. For a
    claim or a challenge: its domain's Setup is already sealed or frozen,
    and a challenge's JSON file has the form of ``challenges``, in the
    current layout, with checkers for the certificates it takes.
3.  A completed run of the reviewing role reviewed the unit's content and
    recorded, when it started, the digests of the unit's files and of what
    they import (``units.review_scope``), and when it ended, the digest of
    its review file. The files, what they import and the review file still
    have exactly those digests: the reviewer saw the bytes being sealed.
    The run is one of its own, which no other run started (its
    ``parent_run`` is null): an agent cannot review in its own run what it
    wrote. The gate asks the same of the published record of the run
    (``content_review_problems``).
4.  The review file ends with ``VERDICT: APPROVE``.
5.  The domain's Lean module builds, and so do a challenge's own module and
    its calibration's (unless skipped explicitly).
6.  For a challenge, unless the build is skipped: its calibration lacks no
    kind, the review run saw its material and what the material imports
    as they are, and the audit proves every target from the three standard
    axioms alone (``lean_audit``), on a tree that holds the same files of
    the challenge, its material and its proofs.

The seal's entry in ``sealed.lock`` records the content's digests, its
imports and its review. For a challenge whose build is not skipped, the
same write appends a calibration record of origin ``seal``
(``attestations``), unless one is effective for exactly this content
already; both are written, or nothing is. A challenge sealed with the build
skipped is not calibrated (``uncalibrated``).

After that, the unit's files are protected like frozen files: every run
treats them as read-only and is voided if they change, and every audit
checks their hashes. So is its review file, and so are the material and the
review file of every record in force (``freeze.record_in_force``). Seals
are append-only with respect to a trusted git revision
(``freeze.check_against_ref``); a sealed unit is sealed again only after
``unseal``.

A seal does not say that the Setup matches the source. Only a human review
says that. It says that an independent agent approved exactly these bytes
and that they cannot change afterwards.

Attested evidence
=================

``attest`` records the calibration of a sealed challenge that has none in
force, from a review of its material alone, and never changes the seal, so
the units that import the challenge keep their level. ``revoke`` withdraws
a record.

A frozen challenge is never attested. It is calibrated before it is frozen,
and it is frozen without being unsealed: a record of origin ``seal`` or
``migrate`` rests on the review that the seal names, so it counts only
while the seal entry exists (``attestations``).

A unit unsealed and sealed again keeps its records, and one that attests
bytes that changed meanwhile is out of force. A record of origin ``seal``
or ``migrate`` rests on the review of the old seal, so the new seal, which
names a new review, writes a new record; a solution that relied on the old
one keeps counting while the new one attests the same bytes
(``attestations.effective_for``).

Derived seals
=============

A solution (``solutions``) is a claim whose statement is generated from a
sealed or frozen challenge: it says nothing that the challenge's review has
not seen. ``seal_derived`` seals one without a review run, and with no LLM,
after conditions 1 and 2 above and these:

*   the claim's files are exactly what ``solutions.files`` writes for it, and
    its challenge, in the same domain, is sealed or frozen, not stale and
    calibrated by an effective record, read with the runs that the
    repository publishes as the gate reads it, and so is the conjecture that
    a reduction assumes;
*   the audit still proves the calibration of each of these challenges, on
    the same tree as the solution;
*   the audit proves its theorem from the three standard axioms alone, on a
    tree that holds the same files of the claim, its proof's folder
    included; or, for a solution that gives a certificate, the certificate
    names the side's type and the solution's value, and its checker
    accepts it (``certificates.verify_file``).

Its entry in ``sealed.lock`` has no ``review``; it records the challenge,
the side and the value under ``derived``, and the theorem and its axioms or
the certificate, its imports, and under ``relies_on`` the keys of the
calibration records it relied on. A certificate belongs to its solution's
claim unit, so the seal protects it too. The level of the claim is
``agent``, like that of any seal.
"""

import dataclasses
import json
import pathlib

from loopgt.core import attestations
from loopgt.core import certificates
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import solutions
from loopgt.core import units

# What ``units`` defines, named here for the callers of this module.
SETUP = units.SETUP
CLAIM = units.CLAIM
CHALLENGE = units.CHALLENGE
DRAFT = units.DRAFT
AGENT = units.AGENT
HUMAN = units.HUMAN
LEVELS = units.LEVELS
SETUP_REVIEWER_ROLE = units.SETUP_REVIEWER_ROLE
CLAIM_REVIEWER_ROLE = units.CLAIM_REVIEWER_ROLE
SETUP_REVIEW_FILE = units.SETUP_REVIEW_FILE
CLAIM_REVIEW_FILE = units.CLAIM_REVIEW_FILE
CHALLENGE_REVIEW_SUFFIX = units.CHALLENGE_REVIEW_SUFFIX
APPROVE = units.APPROVE
REVISE = units.REVISE
SealError = units.SealError
ImportsUnreadable = units.ImportsUnreadable
Unit = units.Unit
parse_unit = units.parse_unit
camel_case = units.camel_case
required_files = units.required_files
unit_files = units.unit_files
hashes = units.hashes
material_files = units.material_files
material_hashes = units.material_hashes
module_file = units.module_file
module_imports = units.module_imports
closure = units.closure
imports = units.imports
material_imports = units.material_imports
review_scope = units.review_scope
level = units.level
stale = units.stale
statement_levels = units.statement_levels
result_level = units.result_level
result_stale = units.result_stale
review_file = units.review_file
verdict = units.verdict
uncalibrated = units.uncalibrated

_RUN_RECORD = 'run.json'
_LOG_TAIL = 2000


def _run_problems(unit: Unit, run_id: str, run: dict) -> list[str]:
    """Says what a review run lacks to back anything about a unit: it is a
    completed run of the unit's reviewing role on the unit, and one of its
    own, which no other run started (``parent_run``)."""
    found = []
    if run.get('role') != unit.reviewer_role:
        found.append(f'run {run_id} played "{run.get("role")}", but '
                     f'{unit.name} needs a review by "{unit.reviewer_role}"')
    if run.get('status') != 'completed':
        found.append(f'review run {run_id} has status "{run.get("status")}"')
    if run.get('reviewed_unit') != unit.name:
        found.append(f'run {run_id} reviewed "{run.get("reviewed_unit")}", '
                     f'not {unit.name}: start the review with --unit '
                     f'{unit.name}')
    if run.get('parent_run') is not None:
        found.append(f'review run {run_id} was started inside the run '
                     f'{run.get("parent_run")}: a review that a seal or a '
                     'record rests on is a run of its own')
    return found


def _read_run(root: pathlib.Path, run_id: str) -> dict:
    """Reads the record of a run of this machine."""
    try:
        record = json.loads((root / paths.RUNS_DIR / run_id /
                             _RUN_RECORD).read_text(encoding='utf-8'))
    except (OSError, json.JSONDecodeError) as error:
        raise SealError(f'cannot read review run {run_id}: {error}') from error
    if not isinstance(record, dict):
        raise SealError(f'cannot read review run {run_id}: not an object')
    return record


def _review_run(root: pathlib.Path, unit: Unit, run_id: str) -> dict:
    """Loads and validates the run record of the review (``_run_problems``)."""
    record = _read_run(root, run_id)
    problems = _run_problems(unit, run_id, record)
    if problems:
        raise SealError('; '.join(problems))
    return record


def _kind_problem(unit: Unit, run: dict, run_id: str,
                  review_kind: str) -> str | None:
    """Says whether a review run did not record what it saw, or saw another
    kind of review."""
    if (run.get('review_kind') is None or
            not isinstance(run.get('reviewed_imports'), dict) or
            not isinstance(run.get('reviewed_files'), dict)):
        return (f'review run {run_id} did not record what it reviewed and '
                'what that imports, as runs made before this version did not: '
                f'review {unit.name} again')
    if run['review_kind'] != review_kind:
        return (f'review run {run_id} reviewed the {run["review_kind"]} of '
                f'{unit.name}, not its {review_kind}')
    return None


def _check_verdict(path: pathlib.Path, name: str) -> None:
    """Checks that a review file approves."""
    found = verdict(path)
    if found != APPROVE:
        raise SealError(f'{name} does not end with "{units.VERDICT_PREFIX} '
                        f'{APPROVE}" (found: {found or "no verdict"})')


def _check_digest(path: pathlib.Path, name: str, run: dict,
                  run_id: str) -> None:
    """Checks that a review file approves and is the one the run left."""
    _check_verdict(path, name)
    if run.get('review_sha256') != freeze.digest(path):
        raise SealError(f'{name} is not the review that run {run_id} left '
                        'when it ended. Review again')


def content_review_problems(root: pathlib.Path, unit: Unit, run_id: str,
                            run: dict, files: dict, found_imports: dict,
                            review_sha256: object) -> list[str]:
    """Says what a run lacks to be the review that a seal of a unit's
    content rests on (condition 3 of the module docstring).

    ``seal`` asks it of the record of the run on this machine, with the
    unit's files as they are, and the gate of the record that the tree
    publishes, with what the seal holds (``ci/gate/seal_checks.py``).

    Args:
        root: Repository root.
        unit: The unit.
        run_id: The run's id.
        run: The record of the run.
        files: The content's digests that the seal holds.
        found_imports: What the content imports, with digests, as the seal
            holds it.
        review_sha256: The digest of the review file that the seal names.

    Returns:
        One message per problem: the run is not a review of the unit's
        content of its own (``_run_problems``), or did not see exactly these
        files and imports, a challenge's material and what it imports
        besides, or did not leave this review.
    """
    found = _run_problems(unit, run_id, run)
    problem = _kind_problem(unit, run, run_id, attestations.CONTENT_REVIEW)
    if problem:
        return found + [problem]
    reviewed, seen = run['reviewed_files'], run['reviewed_imports']
    try:
        material = set(material_files(root, unit))
    except domains.DomainError:
        material = set()
    if {
            name: reviewed.get(name) for name in files
    } != files or not set(reviewed) - set(files) <= material:
        found.append(f'its files changed since review run {run_id} started. '
                     'Review the current files again')
    if {
            name: seen.get(name) for name in found_imports
    } != found_imports or (unit.kind != CHALLENGE and seen != found_imports):
        found.append(f'the files it imports changed since review run {run_id} '
                     'started. Review it again')
    if run.get('review_sha256') != review_sha256:
        found.append(f'{review_file(unit)} is not the review that run {run_id} '
                     'left when it ended. Review again')
    return found


def _check_content_review(root: pathlib.Path, unit: Unit,
                          run_id: str) -> tuple[dict, dict, dict]:
    """Checks condition 3 of the module docstring, and that the review
    approves. Returns the run's record, the content and its imports."""
    run = _read_run(root, run_id)
    files, found = hashes(root, unit), imports(root, unit)
    path = root / review_file(unit)
    problems = content_review_problems(
        root, unit, run_id, run, files, found,
        freeze.digest(path) if path.is_file() else None)
    if problems:
        raise SealError(f'{unit.name}: {"; ".join(problems)}')
    _check_verdict(path, review_file(unit))
    return run, files, found


def _check_build(root: pathlib.Path, unit: Unit, runner: lean_audit.Runner,
                 calibration: bool) -> None:
    domain = domains.load(root, unit.domain)
    modules = [domain.lean_module]
    if unit.kind == CHALLENGE:
        modules.append(challenges.module(domain, unit.question))
        if calibration:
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


def _require_sealable(root: pathlib.Path, unit: Unit,
                      found: freeze.Lock) -> None:
    """Checks conditions 1 and 2 of the module docstring."""
    if unit.name in found.units:
        raise SealError(f'{unit.name} is already sealed: unseal it first to '
                        'seal it again')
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
    if unit.kind != CHALLENGE:
        return
    # The legacy layout, transitional: removed in PR C.
    if challenges.legacy_calibration(root, unit.domain, unit.question):
        raise SealError(
            f'{unit.name}: its JSON file lists its calibration: move the '
            'calibration to '
            f'{challenges.calibration_json(unit.domain, unit.question)}')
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


def _read_lock(root: pathlib.Path) -> freeze.Lock:
    try:
        return freeze.read_lock(root)
    except ValueError as error:
        raise SealError(str(error)) from error


def _calibration_tree(root: pathlib.Path, unit: Unit) -> dict[str, str | None]:
    """Hashes a challenge's files, its material and the files of its
    calibration's proofs."""
    domain = domains.load(root, unit.domain)
    folder = challenges.calibration_proof_dir(domain, unit.question)
    found = hashes(root, unit)
    found.update(material_hashes(root, unit))
    found.update({
        name: freeze.digest(root / name)
        for name in freeze.expand_entries(root, [folder])
    })
    return found


def _proofs(root: pathlib.Path, unit: Unit) -> dict[str, str]:
    """The digests of the files of a challenge's calibration's proofs."""
    folder = challenges.calibration_proof_dir(domains.load(root, unit.domain),
                                              unit.question)
    return {
        name: freeze.digest(root / name)
        for name in freeze.expand_entries(root, [folder])
    }


def _calibration_holds(root: pathlib.Path, unit: Unit,
                       runner: lean_audit.Runner,
                       audit_root: pathlib.Path) -> dict[str, list[str]]:
    """Audits a challenge's calibration (condition 6 of the module
    docstring).

    Returns:
        Each theorem of the calibration with its axioms.

    Raises:
        SealError: If the challenge has no calibration, ``audit_root`` holds
            other files of it, of its material or of its proofs, or a target
            is not proved from the standard axioms alone.
    """
    try:
        challenge = challenges.load(root, unit.domain, unit.question)
    except challenges.ChallengeError as error:
        raise SealError(f'{unit.name}: {error}') from error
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


def _calibration_record(root: pathlib.Path, unit: Unit, found: freeze.Lock,
                        entry: dict, run: dict, run_id: str,
                        proved: dict[str, list[str]]) -> dict[str, dict]:
    """Builds the record of origin ``seal`` of a challenge's calibration.

    Returns:
        The record by its key, or nothing if a record is effective for
        exactly this content already.

    Raises:
        SealError: If the review run did not see the material as it is, or
            the record's key is taken.
    """
    materials = material_hashes(root, unit)
    found_imports = material_imports(root, unit)
    if (run['reviewed_files'] != {
            **entry['files'],
            **materials
    } or run['reviewed_imports'] != {
            **entry['imports'],
            **found_imports
    }):
        raise SealError(
            f'{unit.name}: its calibration changed since review run {run_id} '
            'started, or the run did not see it. Review the current files '
            'again')
    after = dataclasses.replace(found, units={**found.units, unit.name: entry})
    if attestations.effective(root, after, unit.name, attestations.CALIBRATION,
                              attestations.repository_reader(
                                  root, unit.name)) is not None:
        return {}
    record = {
        'kind': attestations.CALIBRATION,
        'unit': unit.name,
        'origin': attestations.SEAL,
        'recorded_at': entry['sealed_at'],
        'content': entry['files'],
        'imports': found_imports,
        'files': materials,
        'review': entry['review'],
        'audit': {
            'proofs': _proofs(root, unit),
            'proved': proved
        },
    }
    name = attestations.key_of(record)
    if name in found.attestations:
        raise SealError(f'{name} is taken: seal again')
    return {name: record}


def _check_material(root: pathlib.Path, unit: Unit) -> None:
    """Checks that a challenge's calibration is complete: listed, of every
    kind it needs, and stated."""
    try:
        challenge = challenges.load(root, unit.domain, unit.question)
    except challenges.ChallengeError as error:
        raise SealError(f'{unit.name}: {error}') from error
    problems = challenges.calibration_problems(challenge)
    if problems:
        raise SealError('; '.join(problems))
    missing = [
        name for name, sha in material_hashes(root, unit).items() if sha is None
    ]
    if missing:
        raise SealError(f'{unit.name}: missing files: {", ".join(missing)}')


def _write(root: pathlib.Path, found: freeze.Lock, added: dict[str,
                                                               dict]) -> None:
    """Validates new records against the lock that holds them, then writes
    that lock."""
    reader = attestations.local_reader(root)
    problems = [
        problem for name, record in added.items()
        for problem in attestations.problems(root, found, name, record, reader)
    ]
    if problems:
        raise SealError('; '.join(problems))
    freeze.write_lock(root, found)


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
            reviewed this unit's content.
        skip_build: Do not require the domain's Lean module, or a
            challenge's module, to build, and do not audit a challenge's
            calibration, which leaves it uncalibrated.
        runner: Command runner for the build and the audit; tests replace
            it with a fake.
        audit_root: Where a challenge's calibration is audited, for example
            a fresh work tree of the same commit; defaults to ``root``. It
            must hold the same files of the challenge, of its material and
            of its calibration's proofs.

    Returns:
        The entry written to ``sealed.lock``.

    Raises:
        SealError: If any condition in the module docstring fails. Nothing
            is written in that case.
        domains.DomainError: If the unit's domain cannot be loaded.
    """
    unit = parse_unit(unit_name)
    found = _read_lock(root)
    _require_sealable(root, unit, found)
    run, files, found_imports = _check_content_review(root, unit, review_run)
    entry = {
        'kind': unit.kind,
        'domain': unit.domain,
        'sealed_at': attestations.utc_now(),
        'files': files,
        'imports': found_imports,
        'review': {
            'run_id': review_run,
            'backend': run.get('backend'),
            'model': run.get('model'),
            'endpoint': run.get('endpoint'),
            'file': review_file(unit),
            'sha256': freeze.digest(root / review_file(unit)),
        },
    }
    added = {}
    if not skip_build:
        if unit.kind == CHALLENGE:
            _check_material(root, unit)
        _check_build(root, unit, runner, calibration=unit.kind == CHALLENGE)
        if unit.kind == CHALLENGE:
            proved = _calibration_holds(
                root, unit, runner, root if audit_root is None else audit_root)
            added = _calibration_record(root, unit, found, entry, run,
                                        review_run, proved)
    _write(
        root,
        freeze.Lock(found.schema, {
            **found.units, unit.name: entry
        }, {
            **found.attestations,
            **added
        }), added)
    return entry


def check_attestable(root: pathlib.Path, unit: Unit,
                     found: freeze.Lock) -> None:
    """Checks what ``attest`` asks of a challenge before it reads a review,
    as ``auto-challenge`` asks it before it calibrates one; raises
    ``SealError``."""
    if unit.kind != CHALLENGE:
        raise SealError(f'{unit.name} is not a challenge: only a calibration '
                        'is attested')
    current = level(root, unit.name)
    if current != AGENT:
        raise SealError(
            f'{unit.name} is at level "{current}": only a sealed challenge is '
            'attested, and a frozen one is calibrated before it is frozen')
    # Legacy seals, transitional: removed in PR C.
    if challenges.legacy_calibration(root, unit.domain, unit.question):
        raise SealError(f'{unit.name}: its JSON file lists its calibration: '
                        'migrate the seals first')
    if 'imports' not in found.units[unit.name]:
        raise SealError(f'the seal of {unit.name} records no imports: migrate '
                        'the seals first')
    reasons = stale(root, unit.name)
    if reasons:
        raise SealError(f'{unit.name} is stale: {"; ".join(reasons)}')
    counted = [
        name for name, record in attestations.records(found, unit.name,
                                                      attestations.CALIBRATION)
        if freeze.record_in_force(root, found, name, record)
    ]
    if counted:
        raise SealError(f'{unit.name} has a calibration in force: '
                        f'{", ".join(counted)}. Revoke it first')


def attest(root: pathlib.Path,
           unit_name: str,
           review_run: str,
           runner: lean_audit.Runner = lean_audit.run_subprocess,
           audit_root: pathlib.Path | None = None) -> tuple[str, dict]:
    """Records the calibration of a sealed challenge. Contains no LLM.

    The challenge is sealed and not frozen, not stale, in the current
    layout, and has no calibration in force. A completed run of the Setup
    Reviewer reviewed its calibration alone, saw the content and the
    material with what both import, as they are, and left the calibration's
    review file, which approves. The calibration lacks no kind, it builds,
    and the audit proves every target from the standard axioms alone. The
    seal is never changed.

    Args:
        root: Repository root.
        unit_name: ``<domain>@<question>``.
        review_run: Id of the completed run that reviewed the calibration.
        runner: Command runner for the build and the audit; tests replace
            it with a fake.
        audit_root: Where the calibration is audited; defaults to ``root``.
            It must hold the same files of the challenge, of its material
            and of its calibration's proofs.

    Returns:
        The key of the record appended to ``sealed.lock``, and the record.

    Raises:
        SealError: If a condition fails. Nothing is written in that case.
        domains.DomainError: If the unit's domain cannot be loaded.
    """
    unit = parse_unit(unit_name)
    found = _read_lock(root)
    check_attestable(root, unit, found)
    run = _review_run(root, unit, review_run)
    problem = _kind_problem(unit, run, review_run,
                            attestations.CALIBRATION_REVIEW)
    if problem:
        raise SealError(problem)
    _check_material(root, unit)
    files, found_imports = review_scope(root, unit,
                                        attestations.CALIBRATION_REVIEW)
    if (run['reviewed_files'] != files or
            run['reviewed_imports'] != found_imports):
        raise SealError(
            f'{unit.name}: its files, its calibration or what they import '
            f'changed since review run {review_run} started. Review again')
    review = challenges.calibration_review_file(unit.domain, unit.question)
    _check_digest(root / review, review, run, review_run)
    _check_build(root, unit, runner, calibration=True)
    proved = _calibration_holds(root, unit, runner,
                                root if audit_root is None else audit_root)
    record = {
        'kind': attestations.CALIBRATION,
        'unit': unit.name,
        'origin': attestations.ATTEST,
        'recorded_at': attestations.utc_now(),
        'content': found.units[unit.name]['files'],
        'imports': material_imports(root, unit),
        'files': material_hashes(root, unit),
        'review': {
            'run_id': review_run,
            'backend': run.get('backend'),
            'model': run.get('model'),
            'endpoint': run.get('endpoint'),
            'file': review,
            'sha256': freeze.digest(root / review),
        },
        'audit': {
            'proofs': _proofs(root, unit),
            'proved': proved
        },
    }
    name = attestations.key_of(record)
    if name in found.attestations:
        raise SealError(f'{name} is taken: attest again')
    _write(
        root,
        dataclasses.replace(found,
                            attestations={
                                **found.attestations, name: record
                            }), {name: record})
    return name, record


def revoke(root: pathlib.Path, name: str, reason: str) -> str:
    """Withdraws a record of evidence. Human only.

    Appends a ``revoke`` record that names it; nothing is removed. The
    record stops being in force, and every solution that relied on it is
    stale (``stale``) until an effective record of the same bytes replaces
    it (``attestations.effective_for``).

    Args:
        root: Repository root.
        name: The key of the record.
        reason: Why, in a sentence.

    Returns:
        The key of the ``revoke`` record.

    Raises:
        SealError: If there is no such record, it is a revoke, it is revoked
            already, the reason is empty, or the new key is taken.
    """
    found = _read_lock(root)
    record = found.attestations.get(name)
    if record is None:
        raise SealError(f'{freeze.SEAL_NAME} has no record {name}')
    if record.get('kind') == attestations.REVOKE:
        raise SealError(f'{name} is a revoke: a revoke is never withdrawn')
    if name in attestations.revoked(found):
        raise SealError(f'{name} is revoked already')
    if not reason.strip():
        raise SealError('give the reason of the revoke')
    withdrawal = {
        'kind': attestations.REVOKE,
        'unit': record.get('unit'),
        'revokes': name,
        'reason': reason.strip(),
        'recorded_at': attestations.utc_now(),
    }
    try:
        key = attestations.key_of(withdrawal)
    except ValueError as error:
        raise SealError(f'{name}: {error}') from error
    if key in found.attestations:
        raise SealError(f'{key} is taken: revoke again')
    _write(
        root,
        dataclasses.replace(found,
                            attestations={
                                **found.attestations, key: withdrawal
                            }), {key: withdrawal})
    return key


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


def _relied_on(root: pathlib.Path, unit: Unit, found: freeze.Lock,
               challenge: str) -> str:
    """Returns the key of the effective calibration of a solution's
    challenge, which ``seal_derived`` relies on.

    Raises:
        SealError: If the challenge is a draft, in the legacy layout, stale
            or not calibrated.
    """
    if level(root, challenge) == DRAFT:
        raise SealError(f'{unit.name}: the challenge {challenge} is still '
                        'a draft. Seal or freeze it first')
    domain, _, question = challenge.partition('@')
    # The legacy layout, transitional: removed in PR C.
    if challenges.legacy_calibration(root, domain, question):
        raise SealError(f'{unit.name}: the challenge {challenge} lists its '
                        'calibration in its JSON file: migrate the seals first')
    reason = uncalibrated(root, challenge)
    if reason:
        raise SealError(f'{unit.name}: the challenge {challenge} is not '
                        f'calibrated: {reason}')
    counted = attestations.effective(
        root, found, challenge, attestations.CALIBRATION,
        attestations.published_reader(root, challenge))
    if counted is None:
        raise SealError(f'{unit.name}: the challenge {challenge} is not '
                        'calibrated')
    return counted[0]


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
    found = _read_lock(root)
    _require_sealable(root, unit, found)
    problems = solutions.check(root, unit.domain, unit.claim)
    if problems:
        raise SealError(f'{unit.name}: ' + '; '.join(problems))
    solution = solutions.load(root, unit.domain, unit.claim)
    where = root if audit_root is None else audit_root
    relies_on = []
    for challenge in filter(None, (solution.challenge, solution.assumed)):
        relies_on.append(_relied_on(root, unit, found, challenge))
        _calibration_holds(root, parse_unit(challenge), runner, where)
    if solution.certificate:
        evidence = _certified(root, unit, solution)
    else:
        evidence = _proved(root, unit, runner, where)
    entry = {
        'kind': unit.kind,
        'domain': unit.domain,
        'sealed_at': attestations.utc_now(),
        'files': hashes(root, unit),
        'imports': imports(root, unit),
        'derived': {
            'challenge': solution.challenge,
            'side': solution.side,
            'value': None if solution.value is None else str(solution.value),
            **({
                'assuming': solution.assuming
            } if solution.assuming else {}),
            **evidence,
        },
        'relies_on': sorted(relies_on),
    }
    _write(root,
           dataclasses.replace(found, units={
               **found.units, unit.name: entry
           }), {})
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


def unseal(root: pathlib.Path, unit_name: str) -> list[str]:
    """Removes a seal. Human only.

    A human does this to correct a sealed unit. Every proof audited against
    the old seal must be audited again. The records of evidence about the
    unit stay; one whose content, material or review then changes is out of
    force by itself. A challenge that a human freezes keeps its seal entry,
    which its calibration rests on (module docstring, "Attested
    evidence").

    While a seal that records no imports rests on the unit's files, the
    unit is not unsealed: that seal could not tell when they change. This
    rule is transitional: removed in PR C.

    Args:
        root: Repository root.
        unit_name: The sealed unit.

    Returns:
        The sealed units whose imports name files of the unit: they are
        stale until they are sealed again on its new seal, or their results
        are lowered.

    Raises:
        SealError: If the unit is not sealed, or a seal that records no
            imports rests on its files.
    """
    found = _read_lock(root)
    if unit_name not in found.units:
        raise SealError(f'{unit_name} is not sealed')
    files = set(found.units[unit_name]['files'])
    others = {
        name: entry
        for name, entry in sorted(found.units.items())
        if name != unit_name
    }
    blocking = [
        name for name, entry in others.items()
        if 'imports' not in entry and units.rests_on(root, name, files)
    ]
    if blocking:
        raise SealError(
            f'{unit_name} is not unsealed: {", ".join(blocking)} rest on its '
            'files and their seals record no imports. Migrate the seals first')
    freeze.write_lock(root, dataclasses.replace(found, units=others))
    return [
        name for name, entry in others.items()
        if freeze.is_digests(entry.get('imports')) and files &
        set(entry['imports'])
    ]
