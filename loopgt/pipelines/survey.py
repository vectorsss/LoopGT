"""The survey: an unattended run that rewrites a domain's open questions.

``auto-research <d> --survey`` starts one Researcher headless on a new
``agent/`` branch. It follows ``agents/prompts/survey.md``: from the
literature, the results on the home branch and the local notes it rewrites
``domains/<d>/frontier.md`` (``frontier``), and it commits that file. A
question it drops it retires in the register of the questions,
``domains/<d>/questions.json`` (``questions``), which it commits too. It
develops no claim and starts no Reviewer.

The survey starts on a home branch only, ``main`` or a paper's
(``delivery``, "Home branches"), because its pull request, or its stage of
a paper, holds nothing but those files and the record of the run. It
creates its branch only after it has checked what can fail without the
agent (``pipeline.check_start``), and deletes it again if the agent does
not start. Afterwards the pipeline
checks, from git and the files alone, that the agent's commits change the
open questions and no other file, that nothing is left uncommitted, that the
file has its form, and that the agent only retired questions in the
register, every question it dropped and none that the list keeps. Then a
Reviewer checks and ranks the questions, and the pipeline merges the
survey's order with the review's and commits both (``survey_review``). A
survey with problems, its review's among them, is not delivered. One
without gets two more commits of the pipeline's own: the register gives each
new question its number (``questions.update``), in the merged order, and the
domain's record of runs, ``domains/<d>/runs.json``, adds the runs of the
survey and of its review (``unit_runs``).

However the survey ends, HEAD returns to the home branch, unless the work
tree has changes. A research round started on the survey's branch would add
a claim to it, and the gate fails a claim whose pull request changes the
file (``ci/gate/review_gate.py``).

A run that made no commit is an error, never an interrupted round
(``interruption``): a later run would resume it as a round of research.

The owner's questions
=====================

``auto-paper --questions <file>`` hands the survey a short Markdown file of
questions that the owner wrote (``read_questions``), as ``scout`` takes it.
They end the Researcher's task, as leads to consider besides the
literature, so the published ``prompt.md`` of its run holds them. Nothing
else changes: the review of the survey never sees them, and ranks the
questions as blindly as without them.
"""

from collections.abc import Mapping
import dataclasses
import datetime
import pathlib

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import research
from loopgt.pipelines import survey_review
from loopgt.records import frontier
from loopgt.records import questions
from loopgt.records import unit_runs

PROMPT = 'agents/prompts/survey.md'
# The most characters that a file of the owner's questions may have.
MAX_QUESTIONS = 20000


@dataclasses.dataclass(frozen=True)
class SurveyOptions:
    """Options of a survey.

    Attributes:
        permission: Permission level of the Researcher, or None for the
            environment's level and then ``pipeline.DEFAULT_PERMISSION``.
        allow_unlocked: Start the run even if ``freeze.check`` fails.
        deliver: One of ``delivery.LEVELS``. The Researcher commits in any
            case; ``push`` and ``pr`` push the branch and open its pull
            request.
        bot: The Researcher acts on GitHub as the bot, and delivery pushes
            and opens the pull request as the bot (``delivery``, "Who
            pushes").
        questions: The owner's questions, the text of a file that
            ``read_questions`` read, or ''.
    """
    permission: str | None = None
    allow_unlocked: bool = False
    deliver: str = delivery.NONE
    bot: bool = False
    questions: str = ''


@dataclasses.dataclass(frozen=True)
class SurveyOutcome:
    """What a survey left behind.

    Attributes:
        run_id: The Researcher's run.
        branch: The branch that holds the commits.
        commits: The commits of the survey, oldest first.
        problems: What is wrong with them. If there is any, nothing was
            delivered.
        delivered: What delivery did.
        review: The review of the survey, merged, if it was recorded.
        review_run: The run of its Reviewer, if one started.
    """
    run_id: str
    branch: str
    commits: tuple[str, ...]
    problems: tuple[str, ...]
    delivered: delivery.Delivered = delivery.Delivered()
    review: survey_review.Review | None = None
    review_run: str | None = None


def read_questions(root: pathlib.Path, file: str) -> tuple[str, str]:
    """Reads a file of the owner's questions (module docstring).

    Args:
        root: Repository root.
        file: The file, relative to the working directory or absolute. It
            lies in the repository, in ``notes/`` for example, so that a
            command can name it from the root.

    Returns:
        Its path from the root, and its text.

    Raises:
        PipelineError: If it lies outside the repository, does not exist, is
            not text, is empty or has more than ``MAX_QUESTIONS``
            characters.
    """
    path = pathlib.Path(file).resolve()
    if not path.is_relative_to(root.resolve()):
        raise pipeline.PipelineError(
            f'{file} is outside the repository: copy it to notes/ first')
    try:
        text = path.read_text(encoding='utf-8')
    except (OSError, UnicodeDecodeError) as error:
        raise pipeline.PipelineError(
            f'cannot read the questions in {file}: {error}') from error
    if not text.strip():
        raise pipeline.PipelineError(f'{file} holds no question')
    if len(text) > MAX_QUESTIONS:
        raise pipeline.PipelineError(
            f'{file} has {len(text)} characters, more than the '
            f'{MAX_QUESTIONS} of a short list of questions')
    return path.relative_to(root.resolve()).as_posix(), text


def survey_task(domain: str,
                home: str = delivery.DEFAULT_BRANCH,
                owner_questions: str = '') -> str:
    """Returns the Researcher's task for a survey of one domain.

    Args:
        domain: The domain.
        home: The branch the survey started from.
        owner_questions: The owner's questions (module docstring), or ''.
    """
    file = frontier.path(domain)
    parts = [
        f'Domain: {domain}. This run is a survey: follow {PROMPT}, not '
        f'agents/prompts/research_loop.md. Rewrite {file} from the '
        f'literature, the results on {home}, the branch you started from, '
        'and the notes in notes/. Develop no claim and start no Reviewer.',
        pipeline.UNATTENDED,
        f'Commit {file}, and {questions.path(domain)} if you retired a '
        'question, and no other file. Write the commit message as AGENTS.md '
        'says: a subject of at most 72 characters, then, after a blank line, '
        'at most two sentences; the CI gate fails the pull request for a '
        'longer subject.',
    ]
    if owner_questions.strip():
        parts.append(
            'The owner asks you to consider the questions that follow, up to '
            'the end of this task. They are leads besides the literature, not '
            f'a list to copy: list one only as {PROMPT} lists any question, if '
            'it is open and precise, with the bounds that you find. Say in '
            'your last message what became of each.\n\n' +
            owner_questions.strip())
    return '\n\n'.join(parts)


def _changed(repository: delivery.Repository, base: str) -> set[str]:
    """Returns every path that some commit since ``base`` changes."""
    output = repository.git('log', '-m', '--no-renames', '--name-only',
                            '--format=', f'{base}..HEAD')
    return set(output.splitlines()) - {''}


def _problems(root: pathlib.Path, repository: delivery.Repository, domain: str,
              base: str) -> list[str]:
    """Lists what is wrong with a survey that made commits."""
    file = frontier.path(domain)
    register = questions.path(domain)
    problems = []
    changed = _changed(repository, base)
    if file not in changed:
        problems.append(f'no commit of the survey changes {file}')
    other = sorted(changed - {file, register})
    if other:
        problems.append(f'a survey commits {file}, and {register} if it '
                        f'retires questions, and nothing else, but this one '
                        f'also changed {", ".join(other)}')
    left = repository.changed_paths()
    if left:
        problems.append(f'the run left uncommitted changes: {", ".join(left)}')
    if (root / file).is_file():
        text = (root / file).read_text(encoding='utf-8', errors='replace')
        problems += [f'{file}: {found}' for found in frontier.problems(text)]
        problems += _register_problems(root, repository, domain, base, text)
    else:
        problems.append(f'{file} does not exist')
    return problems + freeze.check(root)


def _register_problems(root: pathlib.Path, repository: delivery.Repository,
                       domain: str, base: str, text: str) -> list[str]:
    """Lists what is wrong with the agent's change of the register."""
    register = questions.path(domain)
    try:
        listed = repository.git('ls-tree', '--name-only', base, '--', register)
        before = questions.parse(
            repository.git('show', f'{base}:{register}') if listed else '')
        after = questions.load(root, domain)
        others = {
            name: found
            for name, found in questions.all_registers(root).items()
            if name != domain
        }
    except questions.QuestionsError as error:
        return [f'{register}: {error}']
    problems = questions.changes(before, {
        key: value for key, value in after.items() if key in before
    })
    problems += [
        f'question "{question_id}" was added; the pipeline registers new '
        'questions itself' for question_id in after if question_id not in before
    ]
    problems += questions.problems(
        after, pending=[question_id for _, question_id in frontier.ids(text)])
    problems += questions.mismatches(text, after)
    elsewhere = {
        question_id: name for name, found in others.items()
        for question_id in found
    }
    problems += [
        f'question "{question_id}" has an id that {elsewhere[question_id]} '
        'uses'
        for _, question_id in frontier.ids(text)
        if question_id in elsewhere
    ]
    return [f'{register}: {problem}' for problem in problems]


def _summary(domain: str, run_id: str, review: survey_review.Review) -> str:
    """Renders the pull request description."""
    lines = [
        f'Survey of the open questions on `{domain}`, by `auto-research '
        f'{domain} --survey` (run `{run_id}`). It rewrites '
        f'`{frontier.path(domain)}`, and the pipeline numbers its new '
        f'questions in `{questions.path(domain)}`. It holds no claim. An '
        f'agent reviewed it (run `{review.run_id}`, '
        f'`{frontier.review_path(domain)}`), and the order of the file merges '
        "the survey's and the review's; no person has: read the entries "
        'before merging.'
    ]
    lines += [
        f'*   Dropped by the review: `{found}`: {reason}'
        for found, reason in review.dropped
    ]
    lines += [
        f"*   Far apart in the survey's order and the review's: `{found}`"
        for found in review.apart
    ]
    return '\n'.join(lines) + '\n'


def _require_commits(context: pipeline.Context, repository: delivery.Repository,
                     record: run_record.RunRecord, branch: str,
                     commits: tuple[str, ...], home: str) -> None:
    """Refuses a run that failed, was voided, left its branch or is empty.

    The branch is deleted if it has no commit and the work tree is clean.

    Raises:
        PipelineError: If the run did not complete, left HEAD on another
            branch or made no commit.
    """
    left = repository.changed_paths()
    current = repository.branch()
    if (current == branch and not commits and not left and
            repository.drop_empty_branch(branch, home)):
        context.log(f'deleted {branch}, which has no commit')
    pipeline.require_ok(record)
    where = f'{paths.RUNS_DIR}/{record.run_id}/'
    if current != branch:
        raise pipeline.PipelineError(
            f'run {record.run_id} left HEAD on '
            f'"{current or "a detached commit"}", not on {branch}, so nothing '
            f'was checked or delivered; see {where}')
    if commits:
        return
    if left:
        raise pipeline.PipelineError(
            f'run {record.run_id} made no commit and left uncommitted changes '
            f'on {branch}: {", ".join(left)}. Discard them, switch to '
            f'{home} and run the survey again; see {where}')
    raise pipeline.PipelineError(
        f'run {record.run_id} made no commit; see notes/ and {where}')


def _register(context: pipeline.Context, repository: delivery.Repository,
              domain: str) -> tuple[str, ...]:
    """Gives the survey's new questions their numbers, and commits them.

    The commit is the pipeline's, as the bot with ``--bot``, after the
    Researcher's commits (``questions.update``).

    Returns:
        The new commit, if there is one.
    """
    day = datetime.datetime.now(datetime.timezone.utc).date()
    if not questions.update(context.root, domain, day,
                            pipeline.numbers_elsewhere(repository)):
        return ()
    with pipeline.agent_delivery(context, repository) as committer:
        commit = committer.commit(
            f'Register the questions of the survey of {domain}\n\nThe '
            'survey pipeline numbers the new questions and updates titles.',
            [questions.path(domain)])
    return (commit,) if commit else ()


def _record_runs(context: pipeline.Context, repository: delivery.Repository,
                 domain: str, run_ids: list[str]) -> tuple[str, ...]:
    """Adds the runs of the survey and of its review to the domain's record of
    runs, and commits it.

    The commit is the pipeline's, as the bot with ``--bot``, after the
    Researcher's commits (``unit_runs``).

    Returns:
        The new commit, if there is one.
    """
    unit_dir = f'{paths.DOMAINS_DIR}/{domain}'
    if not unit_runs.record_runs(context.root, unit_dir, [
        (run, None)
            for run in unit_runs.with_descendants(context.root, run_ids)
    ]):
        return ()
    with pipeline.agent_delivery(context, repository) as committer:
        commit = committer.commit(
            f'Record the runs of the survey of {domain}\n\nThe survey '
            'pipeline adds the runs to the record of runs of the model.',
            unit_runs.committed_paths(unit_dir))
    return (commit,) if commit else ()


def _run(context: pipeline.Context, repository: delivery.Repository,
         domain: str, options: SurveyOptions, branch: str) -> SurveyOutcome:
    """Runs the Researcher on the survey's branch and delivers its commits."""
    base = repository.git('rev-parse', 'HEAD')
    home = repository.branch()
    record = pipeline.run_role_on_branch(
        context, repository, branch, research.RESEARCHER_ROLE,
        survey_task(domain, home, options.questions))
    commits = tuple(repository.commits_since(base))
    _require_commits(context, repository, record, branch, commits, home)
    problems = tuple(_problems(context.root, repository, domain, base))
    delivered = delivery.Delivered()
    review, review_run = None, ''
    if not problems:
        review, found, review_run = survey_review.review(
            context, repository, domain, base)
        problems += tuple(found)
    if review is not None and not problems:
        commits += (review.commit,) if review.commit else ()
        commits += _register(context, repository, domain)
        commits += _record_runs(context, repository, domain,
                                [record.run_id, review.run_id])
        delivered = pipeline.publish_agent_work(
            context, repository, options.deliver, branch, list(commits),
            f'Survey of the open questions on {domain}',
            _summary(domain, record.run_id, review))
    return SurveyOutcome(run_id=record.run_id,
                         branch=branch,
                         commits=commits,
                         problems=problems,
                         delivered=delivered,
                         review=review,
                         review_run=review_run or None)


def survey(root: pathlib.Path,
           domain: str,
           options: SurveyOptions = SurveyOptions(),
           environ: Mapping[str, str] | None = None,
           executor: runner.Executor = runner.run_subprocess,
           git_runner: delivery.Runner = delivery.run_subprocess,
           log: pipeline.Log = pipeline.log_to_stderr) -> SurveyOutcome:
    """Has a Researcher rewrite a domain's open questions, without a human.

    Args:
        root: Repository root.
        domain: The domain. Its Setup must be sealed or frozen.
        options: Run flags and delivery.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        git_runner: Replaces git and gh in tests.
        log: Receives progress lines.

    Returns:
        The outcome. With problems, nothing was delivered.

    Raises:
        PipelineError: If the Setup is a draft, HEAD is not on a home
            branch, or the run failed, was voided or made no commit.
        domains.DomainError: If the domain does not exist.
        delivery.DeliveryError: If the work tree is not clean, or a git or
            gh command fails.
        backends.BackendError: If no backend can be chosen for the
            Researcher, or it cannot serve the settings.
        run_record.RunRefusedError: If the run is refused, for example because
            the frozen files changed, or ``options.bot`` is set and the bot
            is not set up or gets no token.
        run_record.AgentNotFoundError: If the agent is not installed.
    """
    domains.load(root, domain)
    if seal.level(root, domain) == seal.DRAFT:
        raise pipeline.PipelineError(
            f'the Setup of {domain} is a draft: seal or freeze it first '
            '(python -m loopgt levels)')
    pipeline.require_idle(root)
    repository = delivery.Repository(root, git_runner)
    home = repository.branch()
    if not delivery.is_home(home):
        raise pipeline.PipelineError(
            f'a survey starts on {delivery.DEFAULT_BRANCH} or on the branch of '
            'a paper, because its pull request holds nothing but the open '
            f'questions of {domain}; switch to one of them first')
    context = pipeline.make_context(root,
                                    options.permission,
                                    options.allow_unlocked,
                                    environ,
                                    executor,
                                    log,
                                    bot=options.bot,
                                    roles=(research.RESEARCHER_ROLE,
                                           survey_review.ROLE))
    branch = delivery.branch_for_agents(
        repository, f'{delivery.AGENT_PREFIX}{delivery.slug(domain)}-survey-'
        f'{delivery.stamp()}')
    pipeline.check_start(context, research.RESEARCHER_ROLE, survey_review.ROLE)
    try:
        return _run(context, repository, domain, options, branch)
    finally:
        if repository.is_clean():
            repository.git('switch', '-q', home)
