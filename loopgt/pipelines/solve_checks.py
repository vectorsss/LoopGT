"""The checks of a Solver's attempt (``solve``, "Checking").

What the scheduler of ``--auto-solve`` asks of the branch that a Solver
leaves, before it counts the attempt: what the branch changes, that it
adds one solution and no other file, that the gate's Lean lint takes it,
and that the audit proves its theorem. The scheduler puts them in order
and keeps the outcome (``solve``); the pipelines that deliver a solution
read what its attempt changed with the same function (``changes``).
"""

from collections.abc import Mapping, Sequence
import json
import pathlib
import subprocess
import sys

from loopgt.core import domains
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import solutions
from loopgt.pipelines import delivery

# The modes of an added file that is a file: not a link, not a submodule.
_FILE_MODES = ('100644', '100755')
_MANIFEST = 'lake-manifest.json'
_PACKAGES = '.lake/packages'
# Whom the lint takes the attempt to be from: no maintainer, so that it
# applies the strict rules.
_AUTHOR = 'solver'


def _solution_paths(domain: domains.Domain, claim: str) -> tuple[str, ...]:
    """The paths, from the root, that a solution may add: its JSON file, its
    statement, its records and its proof's folder."""
    statement = solutions.statement_file(domain, claim)
    return (solutions.json_file(domain.name, claim), statement,
            f'{statement.removesuffix(".lean")}/',
            f'{paths.RESULTS_DIR}/{claim}/')


def changes(repository: delivery.Repository, base: str,
            commit: str) -> list[tuple[str, str, str]]:
    """Returns what a commit changes from a base: each file's status, its
    new mode and its path. A rename is a deletion and an addition, so that
    no deletion hides behind one."""
    found = []
    for line in repository.git('diff', '--raw', '--no-renames', '--no-abbrev',
                               base, commit).splitlines():
        meta, _, path = line.partition('\t')
        fields = meta.split()
        if len(fields) == 5 and path:
            found.append((fields[4][0], fields[1], path))
    return found


def change_problems(found: Sequence[tuple[str, str, str]]) -> list[str]:
    """A solution only adds files, and each is a file, not a link."""
    problems = []
    for status, mode, path in found:
        if status != 'A':
            problems.append(f'it changes or deletes {path}, where a solution '
                            'only adds files')
        elif mode not in _FILE_MODES:
            problems.append(f'it adds {path} as a link or a submodule')
    return problems


def found_solution(
        tree: pathlib.Path, domain_name: str,
        changed: Sequence[str]) -> tuple[solutions.Solution | None, list[str]]:
    """Returns the one solution that the added files hold, and the problems
    of step 1 of "Checking" (``solve``)."""
    claims_dir = f'{paths.DOMAINS_DIR}/{domain_name}/{domains.CLAIMS_DIR}/'
    claims = [
        path[len(claims_dir):-len('.json')]
        for path in changed
        if path.startswith(claims_dir) and path.endswith('.json')
    ]
    if len(claims) != 1:
        return None, [f'it adds {len(claims)} claims, not one solution']
    try:
        solution = solutions.load(tree, domain_name, claims[0])
    except solutions.SolutionError as error:
        return None, [str(error)]
    if solution is None:
        return None, [f'{claims[0]} is not a solution of a challenge']
    domain = domains.load(tree, domain_name)
    allowed = _solution_paths(domain, solution.claim)
    others = [
        path for path in changed
        if path not in allowed[:2] and not path.startswith(allowed[2:])
    ]
    return solution, [
        f'it changes {path}, which is not a file of its solution'
        for path in others
    ]


def lint_problems(tree: pathlib.Path, base: str, commit: str, branch: str,
                  env: Mapping[str, str]) -> list[str]:
    """Runs the gate's Lean lint on what a commit adds, under the strict
    rules, before anything of it is built: a file that the lint rejects
    could run code in the audit, or forge its report. A tree without the
    gate is not linted."""
    if not (tree / 'ci' / 'gate').is_dir():
        return []
    done = subprocess.run([
        sys.executable, '-m', 'ci.gate.lean_lint', '--root',
        str(tree), '--base', base, '--head', commit, '--branch', branch,
        '--author', _AUTHOR
    ],
                          cwd=tree,
                          env=dict(env),
                          capture_output=True,
                          text=True,
                          check=False)
    if done.returncode == 0:
        return []
    found = [line.strip() for line in done.stdout.splitlines() if line.strip()]
    return ['the Lean lint rejects it: ' + ' '.join(found[1:] or found)]


def packages_problems(root: pathlib.Path,
                      git_runner: delivery.Runner) -> list[str]:
    """Checks that each Lean package that the work trees share is at the
    commit that ``lake-manifest.json`` names, with no change to its files:
    a Solver's run could reach them through the link of its tree."""
    try:
        manifest = json.loads((root / _MANIFEST).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return []
    problems = []
    for package in manifest.get('packages', []):
        folder = root / _PACKAGES / str(package.get('name'))
        if not (folder / '.git').exists():
            continue
        repository = delivery.Repository(folder, git_runner)
        if repository.git('rev-parse', 'HEAD') != package.get('rev'):
            problems.append(f'the package {package.get("name")} is not at the '
                            f'commit that {_MANIFEST} names')
        elif repository.git('status', '--porcelain', '--untracked-files=no'):
            problems.append(f'files of the package {package.get("name")} are '
                            'changed')
    return problems


def proof_problems(tree: pathlib.Path, solution: solutions.Solution,
                   runner_: lean_audit.Runner) -> list[str]:
    """Audits a solution's proof in a work tree, as ``seal._proved``."""
    theorem = (f'{solutions.namespace(solution.domain, solution.claim)}.'
               f'{solutions.THEOREM}')
    try:
        results = lean_audit.audit(tree,
                                   domains.load(tree, solution.domain),
                                   only=theorem,
                                   runner=runner_)
    except (lean_audit.FrozenFilesChangedError,
            lean_audit.LeanNotFoundError) as error:
        return [f'the audit did not run: {error}']
    proved = [
        result for result in results if result.theorem == theorem and
        result.status == lean_audit.PROVED and not result.literature_axioms
    ]
    if len(results) == 1 and len(proved) == 1:
        return []
    found = ', '.join(f'{result.theorem or "(build)"}: {result.status}'
                      for result in results) or 'nothing audited'
    return [
        f'the audit does not prove {theorem} from the standard axioms alone: '
        f'{found}'
    ]
