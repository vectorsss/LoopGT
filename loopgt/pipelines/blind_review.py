"""A blind second review of a claim.

``blind-review`` starts one Reviewer on a claim, at a commit of the
operator's choice, as if nobody had reviewed the claim before. A later round's
Reviewer reads the earlier reviews; this one does not, so it can find what
they missed. It runs with the settings of its own role
(``LOOPGT_*_REVIEWER``), preferably on another model than theirs.

What the Reviewer finds
=======================

HEAD is detached at the commit, by default the claim's last research commit
(``claim_review.last_research_commit``), in this work tree, because the audit
needs its Lean build. Out of the work tree are

*   the claim's review files, ``response.md`` and ``runs.json``, which names
    the earlier Reviewers;
*   what an earlier review left in the other files (``_mask_summary``,
    ``_mask_record``): the section "Review record" of ``summary.md``, and in
    ``result.json`` the verdict, the grade, the review run and a status that
    only a review gives;
*   the claim's seal, if it is sealed at the commit, and the records about
    it, in ``sealed.lock`` (``pipeline.drop_seal``): the seal protects its
    review file, so the run would not start without it.

These changes are staged, so a plain ``git diff`` does not show them. What
can still be read, ``runs/``, ``notes/``, the history, other branches and
pull requests, the task forbids (``reviewer_task``).

What it leaves
==============

Nothing is recorded and nothing is committed. The review files go to the
run directory, where ``revision`` can read them, and the work tree returns to
the branch, or the commit, that HEAD was on, however the run ends. If the
Reviewer changed anything else, committed, moved a branch or brought an
earlier review back, the review is refused, as it is in a round: a Reviewer
that edits the claim could change what it judges. Copies of the files it
changed stay in its run directory, under ``CHANGED_DIR``.
"""

from collections.abc import Callable, Mapping
import dataclasses
import json
import pathlib
import shutil

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.records import ledger
from loopgt.records import run_files
from loopgt.records import unit_runs

# In the run directory: the files that the Reviewer changed and should not
# have, at their paths in the repository.
CHANGED_DIR = 'changed'

# What recording a review writes to result.json (claim_review).
_REVIEW_FIELDS = ('review_verdict', 'review_significance', 'review_run')
_CANDIDATE = 'candidate'
_UNREVIEWED_STATUSES = (_CANDIDATE, 'evidence')


@dataclasses.dataclass(frozen=True)
class BlindReviewOptions:
    """Options of a blind review.

    Attributes:
        commit: The commit to review, or None for the claim's last research
            commit on HEAD.
        permission: Permission level of the Reviewer, or None for the
            environment's level and then ``pipeline.DEFAULT_PERMISSION``.
        allow_unlocked: Start the run even if ``freeze.check`` fails.
        bot: The Reviewer acts on GitHub as the bot.
    """
    commit: str | None = None
    permission: str | None = None
    allow_unlocked: bool = False
    bot: bool = False


@dataclasses.dataclass(frozen=True)
class BlindReview:
    """A blind review.

    Attributes:
        run_id: The Reviewer's run.
        claim: The claim.
        commit: The commit it was reviewed at.
        verdict: The verdict.
        grade: The grade.
        files: The review files, in the run directory, from the repository
            root. The first one is the review.
    """
    run_id: str
    claim: str
    commit: str
    verdict: str
    grade: str
    files: tuple[str, ...]


@dataclasses.dataclass(frozen=True)
class _Start:
    """Where the repository was before the review.

    Attributes:
        branch: The branch HEAD was on, or ''.
        head: The commit HEAD was on.
        refs: Every branch with its commit.
    """
    branch: str
    head: str
    refs: str


@dataclasses.dataclass(frozen=True)
class _Hidden:
    """What is out of the work tree during the review.

    Attributes:
        removed: The files that are not there, with their content at the
            commit.
        masked: The files that are there without the traces of a review,
            with the content they have instead.
    """
    removed: Mapping[str, bytes]
    masked: Mapping[str, bytes]


@dataclasses.dataclass(frozen=True)
class _Run:
    """The Reviewer's run, done.

    Attributes:
        record: Its record.
        files: The review files it wrote, in its run directory.
        problem: Why the review is refused, or None.
    """
    record: run_record.RunRecord
    files: tuple[str, ...]
    problem: str | None


def reviewer_task(claim: str) -> str:
    """Returns the Reviewer's task for a blind review."""
    return '\n\n'.join([
        f'Review {paths.RESULTS_DIR}/{claim}. This is a blind review: judge '
        'the claim as if nobody had reviewed it before. Its earlier reviews '
        f'and {claim_review.RESPONSE_NAME}, if there are any, are not in the '
        'work tree.',
        f'Read nothing under {paths.RUNS_DIR}/ except your own run directory, '
        'nothing under notes/, no other branch, no commit but HEAD and no '
        'pull request. Do not look for the earlier reviews through git: no '
        'log, no show, no diff against HEAD and no restoring of files.',
        'Nobody is watching this run, so do not ask questions: decide, and say '
        f'in the review what you decided. {pipeline.FOREGROUND}',
        'Write nothing but the review files, and keep scratch files in your '
        'run directory: if anything else in the work tree changes, the review '
        'is refused. Commit nothing and switch to no other branch.',
    ])


def _target(root: pathlib.Path, repository: delivery.Repository, claim: str,
            commit: str | None) -> tuple[str, str]:
    """Returns the commit to review and the claim's domain.

    Raises:
        PipelineError: If there is no such commit, or it has no such claim.
    """
    chosen = commit or 'HEAD'
    try:
        found = repository.git('rev-parse', '--verify', '--quiet',
                               f'{chosen}^{{commit}}')
    except delivery.DeliveryError as error:
        raise pipeline.PipelineError(
            f'there is no commit "{chosen}"') from error
    path = f'{paths.RESULTS_DIR}/{claim}/{ledger.RECORD_NAME}'
    try:
        record = json.loads(repository.git('show', f'{found}:{path}'))
        domain = str(record['domain'])
    except (delivery.DeliveryError, ValueError, KeyError, TypeError) as error:
        raise pipeline.PipelineError(
            f'{path} is missing or unreadable at {found[:12]}. Switch to the '
            f'branch of {claim}, or name a commit that has it') from error
    if commit is None:
        found = claim_review.last_research_commit(root, repository, domain,
                                                  claim)
        if found is None:
            raise pipeline.PipelineError(
                f'no commit on HEAD changes {claim}; name the commit to review')
    _check_lock(repository, found)
    return found, domain


def _check_lock(repository: delivery.Repository, commit: str) -> None:
    """Refuses a commit whose ``sealed.lock`` this version cannot read.

    The run checks the frozen and sealed files of the commit it starts at,
    and this version reads only the current format of the lock: a commit
    from before the migration of the seals cannot be reviewed with it.

    Raises:
        PipelineError: If the lock is there and cannot be read.
    """
    try:
        text = repository.git('show', f'{commit}:{freeze.SEAL_NAME}')
    except delivery.DeliveryError:
        return  # No lock at that commit: nothing is sealed there.
    try:
        freeze.parse_lock(text)
    except ValueError as error:
        raise pipeline.PipelineError(
            f'{freeze.SEAL_NAME} at {commit[:12]} cannot be read by this '
            f'version ({error}), so a review cannot start there. Review a '
            'later commit that has the claim as it is, such as HEAD: '
            '--commit HEAD') from error


def _require_claim(root: pathlib.Path, domain: str, claim: str,
                   commit: str) -> None:
    """Refuses a work tree whose claim has no complete unit.

    Raises:
        PipelineError: If files of the unit are missing.
        domains.DomainError: If the domain does not load.
    """
    domains.load(root, domain)
    unit = seal.parse_unit(f'{domain}:{claim}')
    missing = [
        name for name in seal.required_files(root, unit)
        if not (root / name).is_file()
    ]
    if missing:
        raise pipeline.PipelineError(
            f'{unit.name} has no complete claim unit at {commit[:12]}: '
            f'{", ".join(missing)} missing')


def _mask_summary(text: str) -> str:
    """Returns a summary.md without the record of the last review."""
    return claim_review.remove_section(text, claim_review.RECORD_HEADING)


def _mask_record(text: str) -> str:
    """Returns a result.json that looks like an unreviewed claim's."""
    try:
        record = json.loads(text)
    except ValueError:
        return text
    if not isinstance(record, dict):
        return text
    masked = {
        key: None if key in _REVIEW_FIELDS else value
        for key, value in record.items()
    }
    if record.get('status') not in _UNREVIEWED_STATUSES:
        masked['status'] = _CANDIDATE
    if masked == record:
        return text
    return json.dumps(masked, indent=2, ensure_ascii=False) + '\n'


def _hide(root: pathlib.Path, repository: delivery.Repository, domain: str,
          claim: str) -> _Hidden:
    """Takes earlier reviews of the claim out of the work tree, staged."""
    directory = f'{paths.RESULTS_DIR}/{claim}'
    tracked = [
        path for path in repository.git('ls-files', '-z', '--',
                                        directory).split('\0') if path
    ]
    removed = {
        path: (root / path).read_bytes()
        for path in tracked
        if claim_review.is_review_file(claim, path) or path in (
            f'{directory}/{claim_review.RESPONSE_NAME}',
            f'{directory}/{unit_runs.FILE_NAME}') or
        path.startswith(f'{run_files.directory(directory)}/')
    }
    if removed:
        repository.git('rm', '-q', '--', *removed)
    masks: dict[str, Callable[[str], str]] = {
        f'{directory}/{ledger.SUMMARY_NAME}': _mask_summary,
        f'{directory}/{ledger.RECORD_NAME}': _mask_record,
    }
    masked = {}
    for path, mask in masks.items():
        if path not in tracked:
            continue
        before = (root / path).read_text(encoding='utf-8')
        after = mask(before)
        if after != before:
            (root / path).write_text(after, encoding='utf-8')
            masked[path] = after.encode('utf-8')
    if pipeline.drop_seal(root, f'{domain}:{claim}'):
        masked[freeze.SEAL_NAME] = (root / freeze.SEAL_NAME).read_bytes()
    if masked:
        repository.git('add', '--', *masked)
    return _Hidden(removed, masked)


def _written(root: pathlib.Path, claim: str, hidden: _Hidden) -> list[str]:
    """Lists the review files that the Reviewer wrote, the review first."""
    directory = f'{paths.RESULTS_DIR}/{claim}'
    found = [
        f'{directory}/{path.name}' for path in (root / directory).glob('*.md')
    ]
    review = f'{directory}/{seal.CLAIM_REVIEW_FILE}'
    return sorted(
        (path for path in found if claim_review.is_review_file(claim, path) and
         hidden.removed.get(path) != (root / path).read_bytes()),
        key=lambda path: (path != review, path))


def _other_changes(root: pathlib.Path, repository: delivery.Repository,
                   hidden: _Hidden, written: list[str]) -> list[str]:
    """Lists what differs from what the Reviewer found, but its review."""
    found = {
        path for path in repository.changed_paths() if path not in written and
        path not in hidden.removed and path not in hidden.masked
    }
    found.update(path for path in hidden.removed
                 if path not in written and (root / path).exists())
    found.update(
        path for path, content in hidden.masked.items()
        if not (root / path).is_file() or (root / path).read_bytes() != content)
    return sorted(found)


def _keep(root: pathlib.Path, run_dir: pathlib.Path, written: list[str],
          other: list[str]) -> tuple[str, ...]:
    """Copies what the Reviewer wrote to its run directory.

    Returns:
        The copies of its review files, from the repository root.
    """
    kept = []
    for path in written:
        copy = run_dir / pathlib.PurePosixPath(path).name
        shutil.copyfile(root / path, copy)
        kept.append(copy.relative_to(root).as_posix())
    for path in other:
        if (root / path).is_file():
            copy = run_dir / CHANGED_DIR / path
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / path, copy)
    return tuple(kept)


def _refs(repository: delivery.Repository) -> str:
    """Returns every branch with its commit, one per line."""
    return repository.git('for-each-ref', '--format=%(refname) %(objectname)',
                          'refs/heads')


def _moved(repository: delivery.Repository, start: _Start,
           commit: str) -> str | None:
    """Says how HEAD or the branches changed during the run, or None."""
    if (repository.branch(), repository.git('rev-parse',
                                            'HEAD')) != ('', commit):
        return f'left {commit[:12]} or committed on it'
    changed = set(start.refs.splitlines()) ^ set(_refs(repository).splitlines())
    if changed:
        names = {
            line.split()[0].removeprefix('refs/heads/') for line in changed
        }
        return (f'ended with other branches: {", ".join(sorted(names))}. '
                'Work trees of one clone share their branches: if another '
                'pipeline ran in this clone meanwhile, run again once it '
                'has stopped')
    return None


def _problem(root: pathlib.Path, record: run_record.RunRecord,
             moved: str | None, other: list[str],
             files: tuple[str, ...]) -> str | None:
    """Says why a Reviewer run left no blind review, or returns None."""
    run = f'the Reviewer run {record.run_id}'
    if record.status == run_record.VOIDED:
        changed = (*record.frozen_violations, *record.identity_violations)
        return f'{run} was voided: it changed {", ".join(changed)}'
    if moved:
        return f'{run} {moved}'
    if other:
        return (f'{run} changed or brought back files that are not its '
                f'review: {", ".join(other)}')
    if not record.ok:
        return f'{run} ended with status "{record.status}"'
    review = f'{paths.RUNS_DIR}/{record.run_id}/{seal.CLAIM_REVIEW_FILE}'
    if review not in files:
        return f'{run} wrote no {seal.CLAIM_REVIEW_FILE}'
    verdict = seal.verdict(root / review)
    grade = ledger.significance(root / review)
    if (verdict not in claim_review.VERDICTS or grade not in ledger.GRADES):
        return (f'the {seal.CLAIM_REVIEW_FILE} of {run} does not end with a '
                f'grade and a verdict (found: {grade or "no grade"}, '
                f'{verdict or "no verdict"})')
    return None


def _review(context: pipeline.Context, repository: delivery.Repository,
            domain: str, claim: str, start: _Start, commit: str) -> _Run:
    """Runs the Reviewer at HEAD, which is the commit to review.

    The work tree is left as the Reviewer left it; what it wrote is kept in
    its run directory, also if the run ends with an exception.
    """
    root = context.root
    _require_claim(root, domain, claim, commit)
    hidden = _hide(root, repository, domain, claim)
    run_dir = None
    written: list[str] = []
    other: list[str] = []
    files: tuple[str, ...] = ()

    def executor(argv, cwd, env, stdin):
        nonlocal run_dir
        run_dir = cwd / env[run_record.RUN_DIR_ENV]
        return context.executor(argv, cwd, env, stdin)

    try:
        record = pipeline.run_role(
            dataclasses.replace(context,
                                executor=executor), claim_review.REVIEWER_ROLE,
            reviewer_task(claim), f'{domain}:{claim}')
    finally:
        if run_dir is not None:
            written = _written(root, claim, hidden)
            other = _other_changes(root, repository, hidden, written)
            files = _keep(root, run_dir, written, other)
    moved = _moved(repository, start, commit)
    return _Run(record, files, _problem(root, record, moved, other, files))


def _put_back(repository: delivery.Repository, start: _Start) -> None:
    """Returns the work tree to where it was, without any change.

    Raises:
        PipelineError: If that fails.
    """
    target = [start.branch] if start.branch else ['--detach', start.head]
    try:
        repository.restore(repository.changed_paths())
        repository.git('switch', '-q', *target)
    except delivery.DeliveryError as error:
        raise pipeline.PipelineError(
            f'the work tree could not return to where it was: {error}. Do it '
            f'by hand: git switch -f {" ".join(target)}') from error


def blind_review(root: pathlib.Path,
                 claim: str,
                 options: BlindReviewOptions = BlindReviewOptions(),
                 environ: Mapping[str, str] | None = None,
                 executor: runner.Executor = runner.run_subprocess,
                 git_runner: delivery.Runner = delivery.run_subprocess,
                 log: pipeline.Log = pipeline.log_to_stderr) -> BlindReview:
    """Has a claim reviewed as if for the first time, and records nothing.

    Args:
        root: Repository root.
        claim: The claim.
        options: The commit and the run flags.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        git_runner: Replaces git in tests.
        log: Receives progress lines.

    Returns:
        The review. HEAD, the branches and the work tree are as before.

    Raises:
        PipelineError: If there is no such claim or commit, or no review came
            about (module docstring). HEAD is back where it was, and the
            message names the files that the Reviewer left.
        domains.DomainError: If the claim's domain does not load.
        delivery.DeliveryError: If the work tree is not clean, or a git
            command fails.
        backends.BackendError: If no backend can be chosen for the Reviewer,
            or it cannot serve the settings.
        run_record.RunRefusedError: If the run is refused, for example because
            the frozen files changed, or ``options.bot`` is set and the bot
            is not set up or gets no token.
        run_record.AgentNotFoundError: If the agent does not start.
    """
    pipeline.require_idle(root)
    repository = delivery.Repository(root, git_runner)
    if not repository.is_clean():
        raise delivery.DeliveryError(
            'the work tree has uncommitted changes; commit or stash them, '
            'because a blind review checks out another commit')
    commit, domain = _target(root, repository, claim, options.commit)
    context = pipeline.make_context(root,
                                    options.permission,
                                    options.allow_unlocked,
                                    environ,
                                    executor,
                                    log,
                                    bot=options.bot,
                                    roles=(claim_review.REVIEWER_ROLE,))
    pipeline.check_start(context, claim_review.REVIEWER_ROLE)
    log(f'{claim}: blind review at ' +
        repository.git('log', '-1', '--format=%h "%s"', commit))
    start = _Start(repository.branch(), repository.git('rev-parse', 'HEAD'),
                   _refs(repository))
    try:
        repository.git('switch', '-q', '--detach', commit)
        run = _review(context, repository, domain, claim, start, commit)
    finally:
        _put_back(repository, start)
    if run.problem:
        raise pipeline.PipelineError(
            f'{run.problem}. There is no blind review; what the Reviewer left '
            f'is in {paths.RUNS_DIR}/{run.record.run_id}/' +
            (f': {", ".join(run.files)}' if run.files else ''))
    review = root / run.files[0]
    return BlindReview(run_id=run.record.run_id,
                       claim=claim,
                       commit=commit,
                       verdict=str(seal.verdict(review)),
                       grade=str(ledger.significance(review)),
                       files=run.files)
