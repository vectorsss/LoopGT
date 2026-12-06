"""Lean audit: the non-LLM verifier for trust levels L1 and L3.

For every target ``{theorem, statement}`` of a domain the audit checks that:

1. the frozen files are unchanged (``freeze.check``);
2. the domain's Lean module builds, and so does the proof module of the
   target's claim, if it has one (below);
3. the type of the theorem is the frozen statement, a proposition, up to
   unfolding of definitions, as Lean's kernel decides it, so the proof is
   checked against the frozen statement and not against whatever type the
   proof file declares;
4. the theorem depends only on the three standard axioms plus
   human-approved literature axioms from ``registry/``, each declared in a
   frozen file;
5. for a claim that is not a solution of a challenge, the statement cannot
   hold vacuously: where it applies ``Holds``, ``Bounded``, ``Weaker``,
   ``StrictlyWeaker``, ``NeverExceeds`` or ``LowersUpperBound`` of
   ``LoopGT.Core``, which say something of every valid instance satisfying
   a condition, it states beside it, as a conjunct, ``Witness`` of the same
   family and condition (for ``Weaker`` and ``StrictlyWeaker``, the
   baseline ``old``), in the statement or in a conjunction inside it whose
   holding makes the statement true (``AuditCheck.lean``, module
   docstring). Otherwise the target is ``vacuous``. Whether a hypothesis of
   the statement can hold is the review's to judge. A solution's statement
   is the challenge's, which its own review judged; a Setup has its
   ``nonempty`` target.

Steps 3 to 5 are made by a fixed Lean program, ``AuditCheck.lean`` next to
this module, and never by a file that the audited modules could change. The
program imports nothing but Lean and loads the built modules as data: no
notation, macro, elaborator or coercion of theirs applies to it, none of
their code runs, and it prints one report line that nothing else can
produce. The statement is therefore the full name of a ``Prop`` definition,
which ``domains`` checks.

A claim ``<claim>`` keeps its statement in ``Claims/<Claim>.lean``, below
the domain's Lean directory, where ``<Claim>`` is the claim's name in
CamelCase. It may keep its proof in a module of its own,
``Claims/<Claim>/Proof.lean``, which the domain's module does not import,
so that two claims never share a file or a build. If that file exists, the
audit builds its module, a failed build fails that claim alone, and the
check of steps 3 and 4 loads it instead of the domain's module. Without it,
the claim is proved in the domain's module, as every manifest target is.

The check also loads the module that states the target: the claim's
statement module, or for a manifest target the domain's ``Statements``
module, if the file exists. A proof module therefore cannot bring in a
statement of its own under the same name, because two modules that declare
one name do not load together. Nor can it declare a statement that the
sealed module lacks: the check reports the module that declares the
statement, and a target whose statement module exists must have its
statement there (for a manifest target, in ``Statements`` or ``Setup``);
otherwise the target is a ``statement_mismatch``.

A challenge (``challenges``) has no theorem of its own: a solution to it is
a claim. Its calibration is audited here like a Setup's targets, with the
unit ``<domain>@<question>``: the targets that
``challenges/<question>/calibration.json`` lists (or a legacy JSON file,
which is transitional: removed in PR C), each statement in the module
``Challenges/<Question>/Calibration``, each theorem in
``Challenges/<Question>/Calibration/Proof``, which the audit builds, and
each checked for vacuity as a claim is. They are not the domain's targets
(``domains``), so the Setup's calibration never sees them. The audit of a
whole domain also builds the module of each challenge, which nothing else
imports, and reports one that does not build as ``build_failed`` under the
module's name, and a challenge whose JSON file or ``calibration.json``
cannot be read under that file's name.

This is weaker than leanprover/comparator, which also replays the proofs in
the kernel, in a sandbox. Moving to Comparator is planned
(``docs/verification.md``).
"""

from collections.abc import Callable, Sequence
import dataclasses
import json
import os
import pathlib
import signal
import subprocess

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths

STANDARD_AXIOMS = frozenset({'propext', 'Classical.choice', 'Quot.sound'})

PROVED = 'proved'
SORRY = 'sorry'
FORBIDDEN_AXIOMS = 'forbidden_axioms'
STATEMENT_MISMATCH = 'statement_mismatch'
BUILD_FAILED = 'build_failed'
VACUOUS = 'vacuous'

_LOG_TAIL = 4000
_TIMEOUT_SECONDS = 3600
_CLAIMS_DIR = 'Claims'
_PROOF_MODULE = 'Proof'
_STATEMENTS_MODULE = 'Statements'

# The Lean program that checks one target, and the prefix of its one line of
# output. The program is found next to this file, so that CI runs the trusted
# copy and never the one in the tree under test.
CHECK_PROGRAM = pathlib.Path(__file__).resolve().with_name('AuditCheck.lean')
REPORT_PREFIX = 'loopgt-audit: '
CHECKED = 'checked'
MISMATCH = 'mismatch'
# The flag that asks the program for step 5, and the status it reports then.
CLAIM_FLAG = '--claim'
UNWITNESSED = 'vacuous'
# The field of a checked report that names the module of the statement.
STATEMENT_MODULE = 'statement_module'

# A runner executes a command in a directory and returns (exit code, output).
Runner = Callable[[Sequence[str], pathlib.Path], tuple[int, str]]


class FrozenFilesChangedError(RuntimeError):
    """The frozen files differ from ``frozen.lock``; nothing was audited."""


class LeanNotFoundError(RuntimeError):
    """The ``lake`` executable is not installed."""


@dataclasses.dataclass(frozen=True)
class TargetResult:
    """Outcome of auditing one target.

    Attributes:
        theorem: The audited theorem, '' when the build of the domain's
            module failed, or the module of a challenge that does not
            build.
        status: One of the status constants of this module.
        axioms: Axioms the theorem depends on.
        literature_axioms: The subset of ``axioms`` that comes from the
            registry. A non-empty value means trust level L3, not L1.
        log: Tail of the Lean output for failures.
    """
    theorem: str
    status: str
    axioms: tuple[str, ...] = ()
    literature_axioms: tuple[str, ...] = ()
    log: str = ''


def run_subprocess(command: Sequence[str],
                   cwd: pathlib.Path,
                   timeout: float = _TIMEOUT_SECONDS) -> tuple[int, str]:
    """Default runner: executes ``command`` in ``cwd``.

    The command runs in a session of its own. If it runs longer than
    ``timeout`` seconds, it is killed with every process it started, and it
    fails: the target it was run for fails, and the audit goes on.

    Args:
        command: Program and arguments.
        cwd: Working directory. Lake runs at the repository root, where
            ``lakefile.toml`` and ``lean-toolchain`` live; elan picks the
            toolchain from the working directory.
        timeout: Seconds the command may run.

    Returns:
        The exit code and the combined stdout and stderr.

    Raises:
        LeanNotFoundError: If the program is not installed.
    """
    try:
        # pylint: disable-next=consider-using-with
        process = subprocess.Popen(command,
                                   cwd=cwd,
                                   stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT,
                                   text=True,
                                   start_new_session=True)
    except FileNotFoundError as error:
        raise LeanNotFoundError(
            f'`{command[0]}` not found. Install Lean with elan: '
            'https://lean-lang.org/install/') from error
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.communicate()
        return 1, (f'`{" ".join(command[:4])}` did not finish within '
                   f'{timeout:g} s')
    return process.returncode, output


def approved_literature_axioms(root: pathlib.Path) -> frozenset[str]:
    """Returns the registry axioms that a human has approved."""
    registry = root / paths.AXIOM_REGISTRY
    if not registry.is_file():
        return frozenset()
    entries = json.loads(registry.read_text(encoding='utf-8')).get('axioms', [])
    return frozenset(
        entry['name'] for entry in entries if entry.get('approved_by'))


def check_command(target: domains.Target,
                  imports: Sequence[str],
                  claim: bool = False) -> list[str]:
    """Returns the command that checks one target (module docstring).

    Args:
        target: The target.
        imports: The modules the check loads, as ``claim_modules`` lists
            them.
        claim: Whether to check that the statement cannot hold vacuously
            (step 5).
    """
    return [
        'lake', 'env', 'lean', '--run',
        str(CHECK_PROGRAM), *((CLAIM_FLAG,) if claim else ()), target.theorem,
        target.statement, *imports
    ]


def guarded(root: pathlib.Path, target: domains.Target) -> bool:
    """Whether a target's statement is checked for vacuity (step 5).

    Returns:
        True for a claim whose file names no challenge: a claim that is no
        solution; and for a challenge's calibration. A file that cannot be
        read counts as a claim.
    """
    if '@' in target.unit:
        return True
    domain, _, claim = target.unit.partition(':')
    if not claim:
        return False
    try:
        raw = json.loads(
            (root / paths.DOMAINS_DIR / domain / domains.CLAIMS_DIR /
             f'{claim}.json').read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return True
    return not (isinstance(raw, dict) and 'challenge' in raw)


def parse_report(output: str) -> dict | None:
    """Reads the report of ``AuditCheck.lean`` from its output.

    Args:
        output: The program's standard output and standard error.

    Returns:
        The report, or None unless exactly one line starts with
        ``REPORT_PREFIX`` and the rest of it is a JSON object.
    """
    lines = [
        line[len(REPORT_PREFIX):]
        for line in output.split('\n')
        if line.startswith(REPORT_PREFIX)
    ]
    if len(lines) != 1:
        return None
    try:
        report = json.loads(lines[0])
    except ValueError:
        return None
    return report if isinstance(report, dict) else None


def _parse_axioms(report: dict) -> list[tuple[str, str]] | None:
    """Returns the (name, module) pairs of a checked report, or None."""
    entries = report.get('axioms')
    if not isinstance(entries, list):
        return None
    axioms = []
    for entry in entries:
        if not isinstance(entry, dict):
            return None
        name, module = entry.get('name'), entry.get('module')
        if not isinstance(name, str) or not isinstance(module, str):
            return None
        axioms.append((name, module))
    return axioms


def _module_file(module: str) -> str:
    """The source file of a library module, relative to the root."""
    return f'{paths.LEAN_DIR}/{module.replace(".", "/")}.lean'


def _if_present(root: pathlib.Path, module: str) -> list[str]:
    """Returns ``[module]`` if its source file exists, else ``[]``."""
    file = root.joinpath(paths.LEAN_DIR,
                         *module.split('.')).with_suffix('.lean')
    return [module] if file.is_file() else []


def claim_modules(root: pathlib.Path, domain: domains.Domain,
                  target: domains.Target) -> tuple[str | None, list[str]]:
    """Says what the check of a target builds and loads.

    Args:
        root: Repository root.
        domain: The target's domain.
        target: The target.

    Returns:
        The claim's own proof module, which the audit builds, or None if
        the target is proved in the domain's module (module docstring); and
        the modules that the check loads.
    """
    question = target.unit.partition('@')[2]
    if question:
        proof_module = challenges.calibration_proof_module(domain, question)
        return proof_module, _if_present(
            root, challenges.calibration_module(domain,
                                                question)) + [proof_module]
    claim = target.unit.partition(':')[2]
    if not claim:
        statements = f'{domain.lean_module}.{_STATEMENTS_MODULE}'
        return None, _if_present(root, statements) + [domain.lean_module]
    # The CamelCase of `scaffold.camel_case`, which `seal.unit_files` uses,
    # written out so that the audit runs frozen code only.
    camel = ''.join(part.capitalize() for part in claim.split('_'))
    statement_module = f'{domain.lean_module}.{_CLAIMS_DIR}.{camel}'
    proof_module = f'{statement_module}.{_PROOF_MODULE}'
    imports = _if_present(root, statement_module)
    if _if_present(root, proof_module):
        return proof_module, imports + [proof_module]
    return None, imports + [domain.lean_module]


def statement_modules(root: pathlib.Path, domain: domains.Domain,
                      target: domains.Target) -> frozenset[str] | None:
    """The modules that may declare a target's statement (module docstring).

    Returns:
        For a challenge's calibration, its statement module; for a claim,
        its statement module if the file exists; for a manifest target, the
        Setup's and the ``Statements`` module if the latter exists; None
        where nothing is required.
    """
    question = target.unit.partition('@')[2]
    if question:
        return frozenset({challenges.calibration_module(domain, question)})
    claim = target.unit.partition(':')[2]
    if claim:
        camel = ''.join(part.capitalize() for part in claim.split('_'))
        found = _if_present(root, f'{domain.lean_module}.{_CLAIMS_DIR}.{camel}')
        return frozenset(found) or None
    statements = f'{domain.lean_module}.{_STATEMENTS_MODULE}'
    if not _if_present(root, statements):
        return None
    return frozenset({statements, f'{domain.lean_module}.Setup'})


def _audit_target(target: domains.Target,
                  imports: Sequence[str],
                  root: pathlib.Path,
                  literature: frozenset[str],
                  frozen: frozenset[str],
                  runner: Runner,
                  modules: frozenset[str] | None = None) -> TargetResult:
    """Checks one target with ``AuditCheck.lean`` (module docstring).

    Args:
        target: The target.
        imports: The modules the check loads.
        root: Repository root.
        literature: The approved literature axioms.
        frozen: The frozen files. A literature axiom counts only if a
            frozen file declares it, so that an axiom of the same name
            elsewhere does not pass for it.
        runner: Command runner.
        modules: The modules that may declare the statement, or None
            (``statement_modules``).

    Returns:
        The target's result.
    """
    returncode, output = runner(
        check_command(target, imports, guarded(root, target)), root)
    report = parse_report(output) if returncode == 0 else None
    if report is not None and report.get('status') == MISMATCH:
        return TargetResult(target.theorem,
                            STATEMENT_MISMATCH,
                            log=str(report.get('reason', ''))[-_LOG_TAIL:])
    if report is not None and report.get('status') == UNWITNESSED:
        return TargetResult(target.theorem,
                            VACUOUS,
                            log=str(report.get('reason', ''))[-_LOG_TAIL:])
    axioms = None
    if report is not None and report.get('status') == CHECKED:
        axioms = _parse_axioms(report)
    if axioms is None:
        return TargetResult(target.theorem,
                            BUILD_FAILED,
                            log=output[-_LOG_TAIL:])
    if modules is not None and report.get(STATEMENT_MODULE) not in modules:
        return TargetResult(
            target.theorem,
            STATEMENT_MISMATCH,
            log=(f'{target.statement} is declared in '
                 f'"{report.get(STATEMENT_MODULE)}", not in '
                 f'{" or ".join(sorted(modules))}, the module that states it'))
    names = tuple(name for name, _ in axioms)
    if 'sorryAx' in names:
        return TargetResult(target.theorem, SORRY, axioms=names)
    forbidden = [
        name for name, module in axioms if name not in STANDARD_AXIOMS and
        (name not in literature or _module_file(module) not in frozen)
    ]
    if forbidden:
        return TargetResult(target.theorem, FORBIDDEN_AXIOMS, axioms=names)
    return TargetResult(target.theorem,
                        PROVED,
                        axioms=names,
                        literature_axioms=tuple(
                            sorted(set(names) - STANDARD_AXIOMS)))


def _build_challenges(root: pathlib.Path, domain: domains.Domain,
                      runner: Runner) -> list[TargetResult]:
    """Builds the module of every challenge of a domain.

    Returns:
        One ``BUILD_FAILED`` result per challenge whose module does not
        build or whose Lean file is missing, named by the module.
    """
    failed = []
    for question in challenges.ids(domain.path):
        module = challenges.module(domain, question)
        file = challenges.lean_file(domain, question)
        if not (root / file).is_file():
            failed.append(
                TargetResult(module, BUILD_FAILED, log=f'{file} is missing'))
            continue
        returncode, output = runner(['lake', 'build', module], root)
        if returncode != 0:
            failed.append(
                TargetResult(module, BUILD_FAILED, log=output[-_LOG_TAIL:]))
    return failed


def audit(root: pathlib.Path,
          domain: domains.Domain,
          only: str | None = None,
          runner: Runner = run_subprocess,
          unit: str | None = None) -> list[TargetResult]:
    """Audits the Lean targets of a domain and its challenges' calibration.

    Args:
        root: Repository root.
        domain: The domain to audit.
        only: If given, audit only targets whose theorem name ends with it,
            and build no challenge.
        runner: Command runner; tests replace it with a fake.
        unit: If given, audit only the targets of this unit, such as a
            challenge's calibration, and build no challenge.

    Returns:
        One result per audited target. A failed build of the domain's
        module yields a single ``BUILD_FAILED`` result with an empty theorem
        name, and a failed build of a claim's proof module, or a check
        that ends without exactly one report, yields ``BUILD_FAILED`` for
        that target. A challenge whose module does not build adds a
        ``BUILD_FAILED`` result named by the module.

    Raises:
        FrozenFilesChangedError: If the frozen files changed or are not
            locked. No Lean code is run in that case.
        LeanNotFoundError: If ``lake`` is not installed.
    """
    problems = freeze.check(root)
    if problems:
        raise FrozenFilesChangedError('\n'.join(problems))
    returncode, output = runner(['lake', 'build', domain.lean_module], root)
    if returncode != 0:
        return [TargetResult('', BUILD_FAILED, log=output[-_LOG_TAIL:])]
    literature = approved_literature_axioms(root)
    frozen = frozenset(freeze.expand_entries(root, freeze.read_entries(root)))
    calibration, broken = challenges.calibration_targets(root, domain)
    results = []
    for target in list(domain.targets) + calibration:
        if (only is not None and
                not target.theorem.endswith(only)) or (unit is not None and
                                                       target.unit != unit):
            continue
        results.append(
            _audit_one(root, domain, target, literature, frozen, runner))
    if only is not None:
        return results
    results += _unreadable(domain, broken, unit)
    if unit is None:
        results += _build_challenges(root, domain, runner)
    return results


def _audit_one(root: pathlib.Path, domain: domains.Domain,
               target: domains.Target, literature: frozenset[str],
               frozen: frozenset[str], runner: Runner) -> TargetResult:
    """Builds a target's own proof module, if it has one, and checks it."""
    proof_module, imports = claim_modules(root, domain, target)
    if proof_module is not None:
        returncode, output = runner(['lake', 'build', proof_module], root)
        if returncode != 0:
            return TargetResult(target.theorem,
                                BUILD_FAILED,
                                log=output[-_LOG_TAIL:])
    return _audit_target(target, imports, root, literature, frozen, runner,
                         statement_modules(root, domain, target))


def _unreadable(domain: domains.Domain, broken: Sequence[str],
                unit: str | None) -> list[TargetResult]:
    """One ``BUILD_FAILED`` result per challenge whose JSON file or
    ``calibration.json`` cannot be read, of the domain or of the unit, named
    by the file."""
    if unit is not None:
        question = unit.partition('@')[2]
        broken = [
            name for name in broken if question and name in (
                challenges.json_file(domain.name, question),
                challenges.calibration_json(domain.name, question))
        ]
    return [
        TargetResult(name, BUILD_FAILED, log=f'{name} cannot be read')
        for name in broken
    ]


def all_proved(results: Sequence[TargetResult]) -> bool:
    """Returns whether the audit ran on at least one target and all passed."""
    return bool(results) and all(result.status == PROVED for result in results)
