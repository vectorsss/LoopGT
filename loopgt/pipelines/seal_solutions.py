"""Sealing solutions after their merge, without a review and without an LLM.

A solution (``loopgt.core.solutions``) is generated from a sealed or frozen
challenge, so its statement needs no review: only its proof needs checking,
and the audit checks it. An agent pull request may not change
``sealed.lock``, so a solution reaches ``main`` with the status
``candidate``, and ``seal_solutions`` runs after the merge, outside any agent
run:

1.  It finds every solution on HEAD that is still a draft, has the status
    ``candidate`` and solves a sealed or frozen challenge that is
    calibrated, not stale, as is the conjecture that a reduction assumes
    (``seal.uncalibrated``).
2.  It checks out HEAD again into a fresh work tree, which shares only the
    built Lean packages of the repository, and runs Lean there with an
    environment that holds no credentials (``sandbox_environment``). A
    proof's code that runs while Lean builds it then finds neither the
    owner's tokens in its environment nor a build output of the owner's
    work tree to change.
3.  For each solution, ``seal.seal_derived`` checks its files against the
    template, audits its proof in that work tree and seals it.
4.  It sets each sealed solution ``verified``, and regenerates the index of
    the results, ``results/README.md``. Run on every solution, it also
    regenerates an index that is out of date when it seals nothing: a
    result that nothing seals, such as an informal result
    (``loopgt.records.informal``), gets its row this way after its merge.
5.  It retires each open question that a sealed solution settles
    (``settled``): the bounds of its challenge meet, or its conjecture is
    proved or refuted. The register marks it ``answered`` by that solution,
    and its section leaves ``frontier.md`` (``questions.retire``). Run on
    every solution, it does so for every challenge, so that a question
    settled earlier is retired too; run on some (``claims``), only for the
    challenges of those it sealed.
6.  With delivery, it commits ``sealed.lock``, the records, the index and
    the registers and lists of questions that changed as one commit on a
    ``seal/`` branch, for the owner to merge; the index alone, if that is
    all that changed.

A solution that does not hold stays a draft and ``candidate``; the outcome
says why.
"""

from collections.abc import Callable, Collection, Iterator, Mapping
import contextlib
import dataclasses
import json
import os
import pathlib
import shutil
import subprocess
import tempfile

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import settled
from loopgt.core import solutions
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import questions
from loopgt.records import run_files

# What the environment of the audit keeps: what finds the programs and the
# toolchain, and nothing that could hold a credential.
SANDBOX_KEEP = ('PATH', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ')
_TIMEOUT_SECONDS = 3600
_LAKE_PACKAGES = '.lake/packages'

# A factory of runners: given the environment, returns a runner for Lean.
RunnerFactory = Callable[[Mapping[str, str]], lean_audit.Runner]


@dataclasses.dataclass(frozen=True)
class SealSolutionsOutcome:
    """What ``seal_solutions`` did.

    Attributes:
        sealed: The solutions it sealed, as claim units.
        failed: Each solution it could not seal, with the reason.
        skipped: Each draft solution it left alone, with the reason.
        retired: The questions it retired, as challenge units
            ``<domain>@<question>``, each with the solution that settles it.
        delivered: What delivery did.
        index: Whether it regenerated the index of the results.
    """
    sealed: tuple[str, ...] = ()
    failed: dict[str, str] = dataclasses.field(default_factory=dict)
    skipped: dict[str, str] = dataclasses.field(default_factory=dict)
    retired: dict[str, str] = dataclasses.field(default_factory=dict)
    delivered: delivery.Delivered = delivery.Delivered()
    index: bool = False


def sandbox_environment(
        environ: Mapping[str, str] | None = None) -> dict[str, str]:
    """Returns the environment of Lean in the fresh work tree.

    It keeps ``SANDBOX_KEEP`` and points ``HOME`` at an empty directory, so
    that nothing of the owner's home is found through it. ``ELAN_HOME`` names
    the toolchains, which elan otherwise looks for in the home.

    Args:
        environ: The environment to start from. Defaults to ``os.environ``.
    """
    environ = os.environ if environ is None else environ
    found = {key: environ[key] for key in SANDBOX_KEEP if key in environ}
    found['ELAN_HOME'] = environ.get('ELAN_HOME') or str(
        pathlib.Path(environ.get('HOME', str(pathlib.Path.home()))) / '.elan')
    found['HOME'] = tempfile.mkdtemp(prefix='loopgt-home-')
    return found


def subprocess_runner(env: Mapping[str, str]) -> lean_audit.Runner:
    """Returns a runner of Lean that runs with exactly ``env``."""

    def run(command, cwd):
        try:
            completed = subprocess.run(command,
                                       cwd=cwd,
                                       env=dict(env),
                                       capture_output=True,
                                       text=True,
                                       timeout=_TIMEOUT_SECONDS,
                                       check=False)
        except FileNotFoundError as error:
            raise lean_audit.LeanNotFoundError(
                f'`{command[0]}` not found. Install Lean with elan: '
                'https://lean-lang.org/install/') from error
        return completed.returncode, completed.stdout + completed.stderr

    return run


def _candidates(root: pathlib.Path, skipped: dict[str, str], log: pipeline.Log,
                only: Collection[str] | None) -> list[solutions.Solution]:
    """Returns the solutions of step 1 of the module docstring.

    Args:
        root: Repository root.
        skipped: Receives each draft solution it leaves alone, with why.
        log: Receives a line per solution it leaves alone.
        only: The claim units to consider, or None for every one.
    """
    found = []
    for domain in domains.list_names(root):
        pack = root / paths.DOMAINS_DIR / domain
        for claim in domains.claim_ids(pack):
            unit = f'{domain}:{claim}'
            if only is not None and unit not in only:
                continue
            try:
                solution = solutions.load(root, domain, claim)
            except solutions.SolutionError as error:
                skipped[unit] = str(error)
                continue
            if solution is None or seal.level(root, unit) != seal.DRAFT:
                continue
            record = _read_record(root, claim)
            if record.get('status') != 'candidate':
                skipped[unit] = f'its status is {record.get("status")}'
                continue
            reason = _uncalibrated(root, solution)
            if reason:
                skipped[unit] = reason
            else:
                found.append(solution)
    for unit, reason in skipped.items():
        log(f'{unit}: skipped, {reason}')
    return found


def _uncalibrated(root: pathlib.Path, solution: solutions.Solution) -> str:
    """Says why a solution's challenge, or the conjecture that it assumes,
    is not calibrated (``seal.uncalibrated``), or ''."""
    reason = seal.uncalibrated(root, solution.challenge)
    if reason:
        return f'the challenge {solution.challenge} is not calibrated: {reason}'
    reason = (seal.uncalibrated(root, solution.assumed)
              if solution.assumed else None)
    if reason:
        return (f'the conjecture {solution.assumed} that it assumes is not '
                f'calibrated: {reason}')
    return ''


def _record_path(root: pathlib.Path, claim: str) -> pathlib.Path:
    return root / paths.RESULTS_DIR / claim / ledger.RECORD_NAME


def _read_record(root: pathlib.Path, claim: str) -> dict:
    try:
        found = json.loads(_record_path(root, claim).read_text('utf-8'))
    except (OSError, ValueError):
        return {}
    return found if isinstance(found, dict) else {}


@contextlib.contextmanager
def fresh_tree(root: pathlib.Path,
               repository: delivery.Repository,
               revision: str = 'HEAD',
               branch: str | None = None) -> Iterator[pathlib.Path]:
    """Checks a revision out into a fresh work tree that shares the Lean
    packages of the repository, and nothing else of its work tree.

    Args:
        root: Repository root.
        repository: The repository.
        revision: What to check out.
        branch: A new branch to create there and check out, which outlives
            the work tree; HEAD is detached if None.

    Yields:
        The work tree, which is removed afterwards.
    """
    parent = pathlib.Path(tempfile.mkdtemp(prefix=run_files.WORK_TREE_PREFIX))
    tree = parent / 'tree'
    try:
        if branch is None:
            repository.git('worktree', 'add', '--detach', str(tree), revision)
        else:
            repository.git('worktree', 'add', '-b', branch, str(tree), revision)
        packages = root / _LAKE_PACKAGES
        if packages.is_dir():
            (tree / '.lake').mkdir(parents=True, exist_ok=True)
            (tree / _LAKE_PACKAGES).symlink_to(packages,
                                               target_is_directory=True)
        yield tree
    finally:
        if tree.exists():
            repository.git('worktree', 'remove', '--force', str(tree))
        shutil.rmtree(parent, ignore_errors=True)


@contextlib.contextmanager
def sandbox(environ: Mapping[str, str] | None) -> Iterator[dict[str, str]]:
    """Yields ``sandbox_environment``, and removes its home afterwards."""
    env = sandbox_environment(environ)
    try:
        yield env
    finally:
        shutil.rmtree(env['HOME'], ignore_errors=True)


def _seal_each(
        root: pathlib.Path, found: list[solutions.Solution],
        runner: lean_audit.Runner, tree: pathlib.Path,
        log: pipeline.Log) -> tuple[list[solutions.Solution], dict[str, str]]:
    """Seals each solution that holds and sets it ``verified``.

    Returns:
        The sealed solutions, and why each other one was not sealed.
    """
    sealed, failed = [], {}
    for solution in found:
        try:
            seal.seal_derived(root,
                              solution.unit,
                              runner=runner,
                              audit_root=tree)
        except (seal.SealError, domains.DomainError) as error:
            failed[solution.unit] = str(error)
            log(f'{solution.unit}: not sealed: {error}')
            continue
        record = _read_record(root, solution.claim)
        record['status'] = 'verified'
        _record_path(root, solution.claim).write_text(
            json.dumps(record, indent=2, ensure_ascii=False) + '\n',
            encoding='utf-8')
        sealed.append(solution)
        log(f'{solution.unit}: sealed, status verified')
    return sealed, failed


def seal_solutions(
        root: pathlib.Path,
        deliver: str = delivery.NONE,
        runner_factory: RunnerFactory = subprocess_runner,
        git_runner: delivery.Runner = delivery.run_subprocess,
        environ: Mapping[str, str] | None = None,
        log: pipeline.Log = pipeline.log_to_stderr,
        claims: Collection[str] | None = None) -> SealSolutionsOutcome:
    """Seals the merged solutions that hold (module docstring).

    Args:
        root: Repository root, a clean work tree.
        deliver: One of ``delivery.LEVELS``.
        runner_factory: Returns the runner of Lean for an environment;
            tests replace it.
        git_runner: Replaces git and gh in tests.
        environ: The environment that the sandbox starts from. Defaults to
            ``os.environ``.
        log: Receives progress lines.
        claims: Only these claim units, ``<domain>:<claim>``, as the seal
            stage of a paper wants (``paper``); every one if None.

    Returns:
        The outcome.

    Raises:
        PipelineError: If the work tree is not clean or HEAD cannot take a
            seal.
        delivery.DeliveryError: If a git or gh command fails.
    """
    repository = delivery.Repository(root, git_runner)
    if not repository.is_clean():
        raise pipeline.PipelineError(
            'the work tree is not clean: seal-solutions audits HEAD, so '
            'commit or stash your changes first')
    pipeline.check_seal_branch(root, deliver, git_runner)
    skipped: dict[str, str] = {}
    found = _candidates(root, skipped, log, claims)
    sealed: list[solutions.Solution] = []
    failed: dict[str, str] = {}
    if found:
        with sandbox(environ) as env, fresh_tree(root, repository) as tree:
            sealed, failed = _seal_each(root, found, runner_factory(env), tree,
                                        log)
    else:
        log('no solution to seal')
    return SealSolutionsOutcome(sealed=tuple(s.unit for s in sealed),
                                failed=failed,
                                skipped=skipped,
                                **_conclude(root, repository, sealed, claims
                                            is None, deliver, log))


def _conclude(root: pathlib.Path, repository: delivery.Repository,
              sealed: list[solutions.Solution], everywhere: bool, deliver: str,
              log: pipeline.Log) -> dict:
    """Does what follows the seals (steps 4 to 6): the index, the questions
    that the solutions settle, and the delivery.

    Args:
        root: Repository root.
        repository: The repository.
        sealed: The solutions sealed in this run.
        everywhere: The run is on every solution, not on some for a stage
            of a paper: it then regenerates an index that is out of date
            though nothing was sealed, and looks at every challenge.
        deliver: One of ``delivery.LEVELS``.
        log: Receives progress lines.

    Returns:
        The fields ``retired``, ``delivered`` and ``index`` of the outcome.
    """
    index = bool(sealed or everywhere) and ledger.update_index(root)
    if index:
        log(f'regenerated {ledger.INDEX_PATH}')
    retired = _retire(root, sealed, everywhere, log)
    return {
        'retired': {
            f'{r.domain}@{r.question}': r.claim for r in retired
        },
        'delivered': _deliver(sealed, retired, index, deliver, repository),
        'index': index,
    }


def _retire(root: pathlib.Path, sealed: list[solutions.Solution],
            everywhere: bool, log: pipeline.Log) -> list[settled.Settled]:
    """Retires the open questions that sealed solutions settle (step 5).

    Args:
        root: Repository root.
        sealed: The solutions sealed in this run.
        everywhere: Look at every challenge, not only those of ``sealed``.
        log: Receives a line per question retired.

    Returns:
        The questions retired, each with the solution that settles it.
    """
    found = []
    for domain in domains.list_names(root):
        only = None if everywhere else {
            solution.question
            for solution in sealed
            if solution.domain == domain
        }
        if only is not None and not only:
            continue
        answered = {
            item.question: item for item in settled.settled(root, domain, only)
        }
        if not answered:
            continue
        try:
            retired = questions.retire(root, domain, {
                question: item.claim for question, item in answered.items()
            })
        except questions.QuestionsError as error:
            log(f'{domain}: its questions were not retired: {error}')
            continue
        for question in retired:
            log(f'{domain}@{question}: retired, answered by '
                f'{answered[question].claim}')
            found.append(answered[question])
    return found


def _deliver(sealed: list[solutions.Solution], retired: list[settled.Settled],
             index: bool, level: str,
             repository: delivery.Repository) -> delivery.Delivered:
    """Commits the seals, the records, the index and the questions retired
    in one commit; pushes. ``index`` says that the index was regenerated."""
    if level == delivery.NONE or not (sealed or retired or index):
        return delivery.Delivered()
    branch = repository.branch()
    if branch == delivery.DEFAULT_BRANCH:
        branch = f'{delivery.SEAL_PREFIX}solutions-{delivery.stamp()}'
        repository.switch_new(branch)
    files = []
    if sealed:
        files += [
            freeze.SEAL_NAME,
            *(f'{paths.RESULTS_DIR}/{solution.claim}/{ledger.RECORD_NAME}'
              for solution in sealed), ledger.INDEX_PATH
        ]
    elif index:
        files.append(ledger.INDEX_PATH)
    for domain in sorted({item.domain for item in retired}):
        files.append(questions.path(domain))
        if (repository.root / frontier.path(domain)).is_file():
            files.append(frontier.path(domain))
    message, text, body = _words(sealed, retired)
    commit = repository.commit(f'{message}\n\n{text}', files)
    return delivery.publish(repository, level, branch,
                            [commit] if commit else [], message, body)


def _words(sealed: list[solutions.Solution],
           retired: list[settled.Settled]) -> tuple[str, str, str]:
    """Returns the subject and the text of the commit, and the body of the
    pull request."""
    units = ', '.join(solution.unit for solution in sealed)
    answered = ', '.join(f'{item.domain}@{item.question}' for item in retired)
    parts = []
    if sealed:
        message = f'Seal {len(sealed)} solution(s) without a review'
        text = (f'The audit proves {units} from the standard axioms, on a '
                'fresh work tree of HEAD.' +
                (f' It retires the questions that they settle: {answered}.'
                 if retired else ''))
        parts.append(
            f'Seals {units} without a review (`seal.seal_derived`): each '
            'is written from its challenge\'s template, and the audit '
            f'proves it. Review level: `{seal.AGENT}`. Status: `verified`.\n')
    elif retired:
        message = f'Retire {len(retired)} question(s) that solutions settle'
        text = (f'Sealed solutions settle {answered}. Each is answered by '
                'one of them, and its section leaves frontier.md.')
    else:
        message = 'Regenerate the index of the results'
        text = ('The records of the results changed since the index was '
                'written, and nothing was sealed.')
        parts.append('Regenerates `results/README.md` from the records '
                     '(`python -m loopgt status --write`). Nothing is '
                     'sealed.\n')
    if retired:
        parts.append('Retires the open questions that sealed solutions '
                     'settle (`settled`), each `answered` by the solution '
                     'named, with its section taken out of `frontier.md`:\n\n' +
                     ''.join(f'*   `{item.domain}@{item.question}`: '
                             f'`{item.claim}`\n' for item in retired))
    return message, text, '\n'.join(parts)
