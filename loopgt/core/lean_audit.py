"""Lean audit: the non-LLM verifier for trust levels L1 and L3.

For every target ``{theorem, statement}`` of a domain the audit checks that:

1. the frozen files are unchanged (``freeze.check``);
2. the domain's Lean module builds, and so does the proof module of the
   target's claim, if it has one (below);
3. ``example : <statement> := <theorem>`` type-checks, so the proof is
   checked against the frozen statement and not against whatever type the
   proof file declares;
4. ``#print axioms <theorem>`` lists only the three standard axioms plus
   human-approved literature axioms from ``registry/``.

A claim ``<claim>`` keeps its statement in ``Claims/<Claim>.lean``, below
the domain's Lean directory, where ``<Claim>`` is the claim's name in
CamelCase. It may keep its proof in a module of its own,
``Claims/<Claim>/Proof.lean``, which the domain's module does not import,
so that two claims never share a file or a build. If that file exists, the
audit builds its module, a failed build fails that claim alone, and the
check of step 3 imports it instead of the domain's module. Without it, the
claim is proved in the domain's module, as every manifest target is.

The check also imports the module that states the target: the claim's
statement module, or for a manifest target the domain's ``Statements``
module, if the file exists. A proof module therefore cannot bring in a
statement of its own under the same name, because a file that imports two
declarations of one name fails to load.

This is weaker than leanprover/comparator, which replays the environment in
a sandbox. Moving to Comparator is planned (``docs/verification.md``).
"""

from collections.abc import Callable, Sequence
import dataclasses
import json
import pathlib
import re
import subprocess

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths

STANDARD_AXIOMS = frozenset({'propext', 'Classical.choice', 'Quot.sound'})

PROVED = 'proved'
SORRY = 'sorry'
FORBIDDEN_AXIOMS = 'forbidden_axioms'
STATEMENT_MISMATCH = 'statement_mismatch'
BUILD_FAILED = 'build_failed'

_LOG_TAIL = 4000
_TIMEOUT_SECONDS = 3600
_CHECK_FILE = 'Check.lean'
_CLAIMS_DIR = 'Claims'
_PROOF_MODULE = 'Proof'
_STATEMENTS_MODULE = 'Statements'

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
        theorem: The audited theorem, or '' when the build itself failed.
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
                   cwd: pathlib.Path) -> tuple[int, str]:
    """Default runner: executes ``command`` in ``cwd``.

    Args:
        command: Program and arguments.
        cwd: Working directory. Lake runs at the repository root, where
            ``lakefile.toml`` and ``lean-toolchain`` live; elan picks the
            toolchain from the working directory.

    Returns:
        The exit code and the combined stdout and stderr.

    Raises:
        LeanNotFoundError: If the program is not installed.
    """
    try:
        completed = subprocess.run(command,
                                   cwd=cwd,
                                   capture_output=True,
                                   text=True,
                                   timeout=_TIMEOUT_SECONDS,
                                   check=False)
    except FileNotFoundError as error:
        raise LeanNotFoundError(
            f'`{command[0]}` not found. Install Lean with elan: '
            'https://lean-lang.org/install/') from error
    return completed.returncode, completed.stdout + completed.stderr


def approved_literature_axioms(root: pathlib.Path) -> frozenset[str]:
    """Returns the registry axioms that a human has approved."""
    registry = root / paths.AXIOM_REGISTRY
    if not registry.is_file():
        return frozenset()
    entries = json.loads(registry.read_text(encoding='utf-8')).get('axioms', [])
    return frozenset(
        entry['name'] for entry in entries if entry.get('approved_by'))


def parse_axioms(output: str, theorem: str) -> list[str] | None:
    """Extracts the axiom list of ``theorem`` from ``#print axioms`` output.

    Args:
        output: Output of Lean on a file containing ``#print axioms``.
        theorem: The theorem that was queried.

    Returns:
        The axioms, an empty list if there are none, or ``None`` when the
        output contains no axiom report for ``theorem``.
    """
    if f"'{theorem}' does not depend on any axioms" in output:
        return []
    match = re.search(rf"'{re.escape(theorem)}' depends on axioms: \[(.*?)\]",
                      output, re.S)
    if match is None:
        return None
    names = match.group(1).replace('\n', ' ').split(',')
    return [name.strip() for name in names if name.strip()]


def _if_present(root: pathlib.Path, module: str) -> list[str]:
    """Returns ``[module]`` if its source file exists, else ``[]``."""
    file = root.joinpath(paths.LEAN_DIR,
                         *module.split('.')).with_suffix('.lean')
    return [module] if file.is_file() else []


def claim_modules(root: pathlib.Path, domain: domains.Domain,
                  target: domains.Target) -> tuple[str | None, list[str]]:
    """Says what the check of a target builds and imports.

    Args:
        root: Repository root.
        domain: The target's domain.
        target: The target.

    Returns:
        The claim's own proof module, which the audit builds, or None if
        the target is proved in the domain's module (module docstring); and
        the modules that the check file imports.
    """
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


def _audit_target(target: domains.Target, imports: Sequence[str],
                  root: pathlib.Path, allowed: frozenset[str],
                  runner: Runner) -> TargetResult:
    audit_dir = root / paths.LEAN_AUDIT_DIR
    audit_dir.mkdir(parents=True, exist_ok=True)
    check_file = audit_dir / _CHECK_FILE
    # The check file is deliberately a plain Lean file, not a `module`. A
    # plain file that imports modules ignores their visibility
    # annotations, so `#print axioms` sees every proof it depends on.
    check_file.write_text(
        ''.join(f'import {module}\n' for module in imports) + '\n'
        f'example : {target.statement} := {target.theorem}\n\n'
        f'#print axioms {target.theorem}\n',
        encoding='utf-8')
    returncode, output = runner(
        ['lake', 'env', 'lean',
         check_file.relative_to(root).as_posix()], root)
    if returncode != 0:
        return TargetResult(target.theorem,
                            STATEMENT_MISMATCH,
                            log=output[-_LOG_TAIL:])
    axioms = parse_axioms(output, target.theorem)
    if axioms is None:
        return TargetResult(target.theorem,
                            BUILD_FAILED,
                            log=output[-_LOG_TAIL:])
    if 'sorryAx' in axioms:
        return TargetResult(target.theorem, SORRY, axioms=tuple(axioms))
    if set(axioms) - allowed:
        return TargetResult(target.theorem,
                            FORBIDDEN_AXIOMS,
                            axioms=tuple(axioms))
    return TargetResult(target.theorem,
                        PROVED,
                        axioms=tuple(axioms),
                        literature_axioms=tuple(
                            sorted(set(axioms) - STANDARD_AXIOMS)))


def audit(root: pathlib.Path,
          domain: domains.Domain,
          only: str | None = None,
          runner: Runner = run_subprocess) -> list[TargetResult]:
    """Audits the Lean targets of a domain.

    Args:
        root: Repository root.
        domain: The domain to audit.
        only: If given, audit only targets whose theorem name ends with it.
        runner: Command runner; tests replace it with a fake.

    Returns:
        One result per audited target. A failed build of the domain's
        module yields a single ``BUILD_FAILED`` result with an empty theorem
        name, and a failed build of a claim's proof module yields
        ``BUILD_FAILED`` for that claim's target.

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
    allowed = STANDARD_AXIOMS | approved_literature_axioms(root)
    results = []
    for target in domain.targets:
        if only is not None and not target.theorem.endswith(only):
            continue
        proof_module, imports = claim_modules(root, domain, target)
        if proof_module is not None:
            returncode, output = runner(['lake', 'build', proof_module], root)
            if returncode != 0:
                results.append(
                    TargetResult(target.theorem,
                                 BUILD_FAILED,
                                 log=output[-_LOG_TAIL:]))
                continue
        results.append(_audit_target(target, imports, root, allowed, runner))
    return results


def all_proved(results: Sequence[TargetResult]) -> bool:
    """Returns whether the audit ran on at least one target and all passed."""
    return bool(results) and all(result.status == PROVED for result in results)
