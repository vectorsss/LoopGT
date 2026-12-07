"""Records of the sources of challenges sealed before challenges had them.

A challenge keeps the records of the sources that its baselines, its
citations and its calibration cite, ``challenges/<question>/sources.json``,
and the citations of those that its review could not read in full,
``challenges/<question>/unverified.json`` (``loopgt.records.sources``), so
that ``recheck`` can have them read once a person has the texts. The Modeler
writes the records with the challenge, and ``auto-challenge`` the list from
the review. A challenge sealed before then has neither:

```bash
python -m loopgt challenge-sources <d>                  # every one without
python -m loopgt challenge-sources <d> <question> ...   # these
```

For each, one run of the Setup Reviewer, in place, reads the challenge, its
calibration and its reviews, and writes the two files from what they cite
and what the reviews say they read: no search and no review. A challenge
sealed again from a draft older than its records has the list, from its
last review, and no records: the run writes the records and leaves the list
as it is, which the gate keeps as the base has it. ``read`` in a
record says how far the review read the text, the only reader of record a
sealed challenge has. A run that changes another file, or leaves records
that do not have their form (``sources.problems``) or a list with an entry
that no record matches (``sources.unverified_problems``), is refused. The
runs join the domain's record of runs. With delivery, one commit on a
``records/<d>-<stamp>`` branch: a pull request of the owner, which changes
no sealed file.
"""

import dataclasses
import pathlib
from collections.abc import Mapping, Sequence

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import runner
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.records import sources
from loopgt.records import unit_runs

BRANCH_PREFIX = 'records/'


class ChallengeSourcesError(pipeline.PipelineError):
    """The records of a challenge's sources cannot be written."""


@dataclasses.dataclass(frozen=True)
class ChallengeSourcesOptions:
    """Options of ``challenge_sources``.

    Attributes:
        permission: Permission level of the Setup Reviewer, or None for the
            environment's.
        allow_unlocked: Start runs even if ``freeze.check`` fails.
        bot: The Setup Reviewer acts on GitHub as the bot.
        deliver: One of ``delivery.LEVELS``.
    """
    permission: str | None = None
    allow_unlocked: bool = False
    bot: bool = False
    deliver: str = delivery.NONE


@dataclasses.dataclass(frozen=True)
class Written:
    """The records of one challenge.

    Attributes:
        question: The challenge's question.
        run_id: The run that wrote them.
        records: How many sources it recorded.
        unverified: How many of them its review could not read in full.
        kept: Whether the list of unverified sources was there before and
            stayed as it was.
    """
    question: str
    run_id: str
    records: int
    unverified: int
    kept: bool = False


@dataclasses.dataclass(frozen=True)
class ChallengeSourcesOutcome:
    """What ``challenge_sources`` did.

    Attributes:
        written: The challenges that got their records.
        delivered: What delivery did.
    """
    written: tuple[Written, ...]
    delivered: delivery.Delivered = delivery.Delivered()


def missing(root: pathlib.Path, domain: str) -> list[str]:
    """The questions of a domain whose challenge is sealed or frozen and has
    no records of its sources."""
    return [
        question for question in challenges.ids(root / paths.DOMAINS_DIR /
                                                domain)
        if seal.level(root, f'{domain}@{question}') != seal.DRAFT and
        not (root / sources.challenge_path(domain, question)).is_file()
    ]


def task(domain: str, question: str, listed: bool = False) -> str:
    """The Setup Reviewer's task for one challenge.

    Args:
        domain: The domain.
        question: The challenge's question.
        listed: Whether the challenge has its list of unverified sources,
            which then stays as it is.
    """
    folder = f'{paths.DOMAINS_DIR}/{domain}/{challenges.DIR}/{question}'
    unverified = sources.unverified_path(domain, question)
    if listed:
        last = (f'{unverified} lists, from the last review, the sources that '
                'it could not read in full. Leave it as it is: give each of '
                'its entries a record whose "read" is not "full", with the '
                'same authors, title and year.')
    else:
        last = (f'Write {unverified}: '
                f'{{"{sources.UNVERIFIED_KEY}": [...]}}, one citation per '
                'source whose "read" is not "full": authors, title, venue, '
                'year and its DOI or arXiv id, as in "unverified_sources" of '
                'a result.')
    return '\n\n'.join([
        f'This run writes the records of the sources of the sealed challenge '
        f'{domain}@{question}, which it has not got. Read its JSON file, '
        f'{challenges.json_file(domain, question)}, its Lean file, its '
        f'calibration in {folder}/ and the Lean files beside the challenge, '
        f'and its reviews: {domain}/challenges/{question}_review_agent.md '
        f'and, if there is one, {folder}/calibration_review_agent.md. Search '
        'for nothing and review nothing: they were reviewed.',
        f'Write {sources.challenge_path(domain, question)}: one record per '
        'source that a baseline, a citation or a calibration target cites, in '
        'the form of docs/source_records.md for a model, without "uses". Its '
        '"read" says how far the reviews say they read the text: "full" only '
        'if they say they read it in full; "abstract", "quoted" or "none" '
        'if they say they could not, or say nothing of it. Say in "note" '
        'which version they read and what they say of it.', last,
        'Change no other file. Nobody is watching this run, so do not ask '
        'questions. Commit nothing and switch to no other branch. '
        f'{pipeline.FOREGROUND}'
    ])


def _check(root: pathlib.Path, domain: str, question: str) -> tuple[int, int]:
    """Checks the two files of a challenge and returns how many records and
    unverified sources they hold.

    Raises:
        ChallengeSourcesError: If either is missing or not well formed.
    """
    records_path = root / sources.challenge_path(domain, question)
    listed_path = root / sources.unverified_path(domain, question)
    try:
        records = sources.parse(records_path.read_text(encoding='utf-8'))
        listed = sources.read_unverified(
            listed_path.read_text(encoding='utf-8'))
    except (OSError, sources.SourcesError) as error:
        raise ChallengeSourcesError(f'{domain}@{question}: {error}') from error
    problems = (sources.problems(records, result=False, complete=True) +
                sources.unverified_problems(listed, records))
    if problems:
        raise ChallengeSourcesError(f'{domain}@{question}: ' +
                                    '; '.join(problems))
    return len(records), len(listed)


def _write(context: pipeline.Context, repository: delivery.Repository,
           domain: str, question: str) -> Written:
    """Has one challenge's records written, in place, and checks them."""
    root = context.root
    unverified = sources.unverified_path(domain, question)
    kept = (root / unverified).is_file()
    wanted = {sources.challenge_path(domain, question)}
    if not kept:
        wanted.add(unverified)
    before = set(repository.changed_paths())
    record = pipeline.run_in_place(context, repository,
                                   seal.SETUP_REVIEWER_ROLE,
                                   task(domain, question, listed=kept))
    extra = sorted(set(repository.changed_paths()) - before - wanted)
    if extra or record.status != 'completed':
        raise ChallengeSourcesError(
            f'{domain}@{question}: the run {record.run_id} ' +
            (f'changed {", ".join(extra)}'
             if extra else f'ended with status "{record.status}"') +
            f'; its files are in {paths.RUNS_DIR}/{record.run_id}/')
    count, listed = _check(root, domain, question)
    context.log(f'{domain}@{question}: {count} records, {listed} '
                f'unverified{" (kept)" if kept else ""}, by {record.run_id}')
    return Written(question, record.run_id, count, listed, kept)


def challenge_sources(
        root: pathlib.Path,
        domain: str,
        questions: Sequence[str] = (),
        options: ChallengeSourcesOptions = ChallengeSourcesOptions(),
        environ: Mapping[str, str] | None = None,
        executor: runner.Executor = runner.run_subprocess,
        git_runner: delivery.Runner = delivery.run_subprocess,
        log: pipeline.Log = pipeline.log_to_stderr) -> ChallengeSourcesOutcome:
    """Writes the records of the sources of sealed challenges that have none
    (module docstring).

    Args:
        root: Repository root.
        domain: The domain.
        questions: The challenges; every one without records if empty.
        options: The run flags of the Setup Reviewer, and delivery.
        environ: Environment with the ``LOOPGT_*`` settings.
        executor: Replaces the agent subprocess in tests.
        git_runner: Replaces git and gh in tests.
        log: Receives progress lines.

    Returns:
        The outcome.

    Raises:
        ChallengeSourcesError: If a question has no sealed challenge, or has
            records already, or a run leaves records that fail their checks.
        domains.DomainError: If the domain does not load.
        delivery.DeliveryError: If the work tree is not clean, or a git or
            gh command fails.
    """
    domains.load(root, domain)
    pipeline.require_idle(root)
    repository = delivery.Repository(root, git_runner)
    if not repository.is_clean():
        raise delivery.DeliveryError(
            'the work tree has uncommitted changes; commit or stash them')
    todo = missing(root, domain)
    wrong = sorted(set(questions) - set(todo))
    if wrong:
        raise ChallengeSourcesError(
            f'{", ".join(wrong)}: no sealed challenge of {domain} without '
            'records of its sources')
    chosen = list(questions) or todo
    if not chosen:
        log(f'{domain}: every sealed challenge has its records')
        return ChallengeSourcesOutcome(())
    context = pipeline.make_context(root,
                                    options.permission,
                                    options.allow_unlocked,
                                    environ,
                                    executor,
                                    log,
                                    bot=options.bot,
                                    roles=(seal.SETUP_REVIEWER_ROLE,))
    written = tuple(
        _write(context, repository, domain, question) for question in chosen)
    return ChallengeSourcesOutcome(
        written,
        _deliver(repository, domain, written,
                 _record_runs(root, domain, written), options.deliver))


def _record_runs(root: pathlib.Path, domain: str,
                 written: Sequence[Written]) -> list[str]:
    """Adds the runs to the domain's record of runs and returns the paths to
    commit."""
    home = f'{paths.DOMAINS_DIR}/{domain}'
    files = [sources.challenge_path(domain, item.question) for item in written]
    files += [
        sources.unverified_path(domain, item.question)
        for item in written
        if not item.kept
    ]
    if unit_runs.record_runs(root, home,
                             [(item.run_id, None) for item in written]):
        files += unit_runs.committed_paths(home)
    return files


def _deliver(repository: delivery.Repository, domain: str,
             written: Sequence[Written], files: Sequence[str],
             level: str) -> delivery.Delivered:
    """Commits the records in one commit and pushes as asked."""
    if level == delivery.NONE:
        return delivery.Delivered()
    if repository.branch() == delivery.DEFAULT_BRANCH:
        repository.switch_new(f'{BRANCH_PREFIX}{delivery.slug(domain)}-'
                              f'{delivery.stamp()}')
    message = f'Record the sources of the challenges of {domain}'
    commit = repository.commit(f'{message}.', sorted(set(files)))
    body = '\n'.join([
        'Records of the sources of sealed challenges that had none, written '
        'from their files and reviews by a Setup Reviewer, without a search '
        'or a review (`docs/source_records.md`, "Challenges"):', ''
    ] + [
        f'*   `{domain}@{item.question}`: {item.records} records, '
        f'{item.unverified} not read in full, by run `{item.run_id}`'
        for item in written
    ]) + '\n'
    return delivery.publish(repository, level, repository.branch(),
                            [commit] if commit else [], message, body)
