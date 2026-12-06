"""``scout``: the sources of a new paper, from the owner's questions.

Before a paper run, the owner may have nothing but questions. ``scout <d>
--questions <file>`` starts one Reviewer, whose role is the independent
literature search, on ``agents/prompts/scout.md``. Its task holds the
owner's questions (``survey.read_questions``) and the domain's name, and
nothing else. For each question it searches the literature, chooses one seed
paper, the paper whose model the domain will formalise, downloads every text
that is open to read into ``notes/sources/<d>/``, and writes a report there,
``scout.md``. The report lists the papers of each question, which texts were
fetched and under which name, the texts that the owner must fetch by hand,
and ends with the ``auto-paper`` command that starts the paper, with the seed
paper as its source and the owner's questions for its survey
(``next_command``).

It runs with the settings of the Reviewer's role (``LOOPGT_*_REVIEWER``), in
this work tree, on whatever HEAD is on. The domain need not exist; a domain
whose Setup is sealed or frozen needs no source, so it is refused.

What it leaves
==============

Nothing is committed and nothing is recorded in the repository: ``notes/``
is not committed, and no PDF enters the repository. The run is kept as
``blind-review`` keeps its own: its record is in ``runs/<run id>/``, with a
copy of the report. The outcome names the files that the run fetched, the
seed paper's file and whether it is there, and the command to run next.

What fails
==========

The scout has problems if its run fails or is voided, commits, switches
branches or changes a file that git sees, and if the run wrote no report, or
one that lacks a section of ``SECTIONS`` or whose section "Next command"
does not hold the line that the task gives. The outcome lists them, and what
the Reviewer wrote stays where it is.
"""

from collections.abc import Mapping
import dataclasses
import hashlib
import pathlib
import re
import shlex
import shutil

from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import survey

ROLE = claim_review.REVIEWER_ROLE
PROMPT = 'agents/prompts/scout.md'
SOURCES_DIR = 'notes/sources'
REPORT_NAME = 'scout.md'
# The sections of the report, as level-2 headings.
SECTIONS = ('Seed paper', 'Questions', 'To fetch by hand', 'Next command')
NEXT_COMMAND = 'Next command'
# Where the seed paper's file name goes in the line that the task gives.
FILE_PLACEHOLDER = '<file name>'

_COMMAND = 'python -m loopgt auto-paper'
_FILE_NAME = re.compile(r'[A-Za-z0-9][A-Za-z0-9._-]{0,199}')


@dataclasses.dataclass(frozen=True)
class ScoutOptions:
    """Options of a scout.

    Attributes:
        permission: Permission level of the Reviewer, or None for the
            environment's level and then ``pipeline.DEFAULT_PERMISSION``.
        allow_unlocked: Start the run even if ``freeze.check`` fails.
        bot: The Reviewer acts on GitHub as the bot.
    """
    permission: str | None = None
    allow_unlocked: bool = False
    bot: bool = False


@dataclasses.dataclass(frozen=True)
class Scout:
    """What a scout left behind.

    Attributes:
        run_id: The Reviewer's run.
        domain: The domain.
        questions: The file of the owner's questions, from the root.
        report: The report, ``notes/sources/<d>/scout.md``.
        kept: Its copy in the run directory, or '' if the run wrote none.
        fetched: The files that the run added to ``notes/sources/<d>/`` or
            changed there, but the report.
        seed: The seed paper's file, as the report's command names it, or
            ''.
        seed_found: Whether that file is there.
        command: The command to run next, or '' if the report has none that
            fits.
        problems: What is wrong (module docstring).
        voided: Whether the run was voided.
    """
    run_id: str
    domain: str
    questions: str
    report: str
    kept: str
    fetched: tuple[str, ...]
    seed: str
    seed_found: bool
    command: str
    problems: tuple[str, ...]
    voided: bool


@dataclasses.dataclass(frozen=True)
class _Before:
    """The work tree before the run.

    Attributes:
        position: HEAD's branch and commit (``pipeline.position``).
        changed: What git sees changed, each file with its digest.
        sources: The files in ``notes/sources/<d>/``, with their digests.
    """
    position: tuple[str, str] | None
    changed: Mapping[str, str]
    sources: Mapping[str, str]


def directory(domain: str) -> str:
    """Returns the directory of a domain's sources, from the root."""
    return f'{SOURCES_DIR}/{domain}'


def next_command(domain: str, file_name: str, questions: str) -> str:
    """Returns the ``auto-paper`` command that starts the paper.

    Args:
        domain: The domain.
        file_name: The seed paper's file name in ``directory(domain)``.
        questions: The file of the owner's questions, from the root.
    """
    return (f'{_COMMAND} {domain} --source {directory(domain)}/{file_name} '
            f'--questions {shlex.quote(questions)}')


def task(domain: str, questions: str, text: str) -> str:
    """Returns the Reviewer's task for a scout.

    Args:
        domain: The domain.
        questions: The file of the owner's questions, from the root.
        text: Its text.
    """
    folder = directory(domain)
    return '\n\n'.join([
        f'Domain: {domain}. This run is a scout, not a review: follow {PROMPT} '
        'in place of the procedure of your role file. Prepare the sources of '
        f"a new paper on the owner's questions, from {questions}, which end "
        'this task.',
        'Nobody is watching this run, so do not ask questions: decide, and say '
        f'in the report what you decided. {pipeline.FOREGROUND}',
        f'Write nothing but the texts you fetch and the report '
        f'{folder}/{REPORT_NAME}, all in {folder}/, and keep scripts and '
        'scratch files in your run directory. Read nothing under notes/ but '
        f'{folder}/, and nothing under {paths.RUNS_DIR}/ but your run '
        'directory. Commit nothing and switch to no other branch: if anything '
        'else in the work tree changes, the scout has problems.',
        f'The section "{NEXT_COMMAND}" of the report holds this line, with the '
        f'seed paper\'s file name for {FILE_PLACEHOLDER}, also if you could '
        'not fetch it:\n\n' + next_command(domain, FILE_PLACEHOLDER, questions),
        "The owner's questions follow, up to the end of this task.\n\n" +
        text.strip(),
    ])


def _digest(path: pathlib.Path) -> str:
    """Returns the SHA-256 of a file, or '' if it is not one."""
    if not path.is_file():
        return ''
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _changed(root: pathlib.Path,
             repository: delivery.Repository) -> dict[str, str]:
    """Returns what git sees changed, each file with its digest."""
    return {path: _digest(root / path) for path in repository.changed_paths()}


def _sources(root: pathlib.Path, domain: str) -> dict[str, str]:
    """Returns the files in a domain's sources, with their digests."""
    folder = root / directory(domain)
    if not folder.is_dir():
        return {}
    return {
        path.relative_to(root).as_posix(): _digest(path)
        for path in sorted(folder.rglob('*'))
        if path.is_file()
    }


def read_report(text: str, domain: str,
                questions: str) -> tuple[str, str, list[str]]:
    """Reads the seed paper and the command of a report.

    Args:
        text: The report.
        domain: The domain.
        questions: The file of the owner's questions, from the root.

    Returns:
        The seed paper's file, from the root, and the command, both '' if
        the command does not fit, and what is wrong with the report.
    """
    problems = [
        f'it has no section "{title}"' for title in SECTIONS
        if claim_review.section(text, title) is None
    ]
    section = claim_review.section(text, NEXT_COMMAND) or ''
    lines = [
        line.strip()
        for line in section.splitlines()
        if line.strip().startswith(_COMMAND)
    ]
    if len(lines) != 1:
        return '', '', problems + [
            f'its section "{NEXT_COMMAND}" holds {len(lines)} lines that start '
            f'with "{_COMMAND}", not one'
        ]
    try:
        words = shlex.split(lines[0])
    except ValueError as error:
        return '', '', problems + [f'its command does not parse: {error}']
    folder = directory(domain)
    source = ''
    if '--source' in words[:-1]:
        source = words[words.index('--source') + 1]
    file_name = source.removeprefix(f'{folder}/')
    if file_name == source or not _FILE_NAME.fullmatch(file_name):
        return '', '', problems + [
            f'its command names no file in {folder}/ as --source, in letters, '
            'digits, dots, hyphens and underscores'
        ]
    command = next_command(domain, file_name, questions)
    if words != shlex.split(command):
        return '', '', problems + [
            f'its command is not the one its task gives: {command}'
        ]
    return source, command, problems


def _run_problems(root: pathlib.Path, repository: delivery.Repository,
                  record: run_record.RunRecord, before: _Before) -> list[str]:
    """Lists what is wrong with the run, but its report."""
    run = f'the Reviewer run {record.run_id}'
    if record.status == run_record.VOIDED:
        changed = (*record.frozen_violations, *record.identity_violations)
        return [f'{run} was voided: it changed {", ".join(changed)}']
    problems = []
    if not record.ok:
        problems.append(f'{run} ended with status "{record.status}"')
    if pipeline.position(repository) != before.position:
        problems.append(f'{run} committed or switched branches')
    after = _changed(root, repository)
    other = sorted(path for path in set(after) | set(before.changed)
                   if after.get(path) != before.changed.get(path))
    if other:
        problems.append(f'{run} changed files outside {SOURCES_DIR}/: '
                        f'{", ".join(other)}')
    return problems


def _keep(root: pathlib.Path, report: str, run_id: str) -> str:
    """Copies the report to the run directory; returns the copy's path."""
    copy = root / paths.RUNS_DIR / run_id / REPORT_NAME
    copy.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(root / report, copy)
    return copy.relative_to(root).as_posix()


def _outcome(root: pathlib.Path, repository: delivery.Repository, domain: str,
             questions: str, record: run_record.RunRecord,
             before: _Before) -> Scout:
    """Checks what the run left, and keeps a copy of its report."""
    report = f'{directory(domain)}/{REPORT_NAME}'
    after = _sources(root, domain)
    problems = _run_problems(root, repository, record, before)
    kept, seed, command = '', '', ''
    if after.get(report, '') in ('', before.sources.get(report, '')):
        problems.append(f'the run wrote no {report}')
    else:
        kept = _keep(root, report, record.run_id)
        text = (root / report).read_text(encoding='utf-8', errors='replace')
        seed, command, found = read_report(text, domain, questions)
        problems += [f'{report}: {problem}' for problem in found]
    fetched = [
        path for path, digest in after.items()
        if path != report and digest != before.sources.get(path)
    ]
    return Scout(run_id=record.run_id,
                 domain=domain,
                 questions=questions,
                 report=report,
                 kept=kept,
                 fetched=tuple(fetched),
                 seed=seed,
                 seed_found=bool(seed) and (root / seed).is_file(),
                 command=command,
                 problems=tuple(problems),
                 voided=record.status == run_record.VOIDED)


def scout(root: pathlib.Path,
          domain: str,
          questions: str,
          options: ScoutOptions = ScoutOptions(),
          environ: Mapping[str, str] | None = None,
          executor: runner.Executor = runner.run_subprocess,
          git_runner: delivery.Runner = delivery.run_subprocess,
          log: pipeline.Log = pipeline.log_to_stderr) -> Scout:
    """Has a Reviewer prepare the sources of a new paper, and commits nothing.

    Args:
        root: Repository root.
        domain: The name of the domain to come.
        questions: The file of the owner's questions
            (``survey.read_questions``).
        options: The run flags.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        git_runner: Replaces git in tests.
        log: Receives progress lines.

    Returns:
        The outcome. With problems, the report may be missing or wrong.

    Raises:
        PipelineError: If the domain's name is not valid, its Setup is sealed
            or frozen, or the file of questions cannot be read.
        backends.BackendError: If no backend can be chosen for the Reviewer,
            or it cannot serve the settings.
        run_record.RunRefusedError: If the run is refused, for example because
            the frozen files changed, or ``options.bot`` is set and the bot
            is not set up or gets no token.
        run_record.AgentNotFoundError: If the agent does not start.
    """
    if not domains.is_valid_name(domain):
        raise pipeline.PipelineError(f'"{domain}" is not a valid domain name')
    if seal.level(root, domain) != seal.DRAFT:
        raise pipeline.PipelineError(
            f'the Setup of {domain} is sealed or frozen, so a paper on it '
            f'needs no source: run auto-paper {domain}, with --questions and '
            '--survey for a survey of the questions')
    file, text = survey.read_questions(root, questions)
    pipeline.require_idle(root)
    repository = delivery.Repository(root, git_runner)
    context = pipeline.make_context(root,
                                    options.permission,
                                    options.allow_unlocked,
                                    environ,
                                    executor,
                                    log,
                                    bot=options.bot,
                                    roles=(ROLE,))
    pipeline.check_start(context, ROLE)
    (root / directory(domain)).mkdir(parents=True, exist_ok=True)
    before = _Before(pipeline.position(repository), _changed(root, repository),
                     _sources(root, domain))
    log(f'{domain}: scout for the questions in {file}')
    record = pipeline.run_role(context, ROLE, task(domain, file, text))
    return _outcome(root, repository, domain, file, record, before)
