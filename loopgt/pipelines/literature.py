"""The literature of a statement, searched before anything is modelled.

A paper may start from a question that its owner wrote down
(``loopgt.records.statement``), with no paper to formalise. Before a model is
written, one Reviewer, whose role is the independent literature search,
follows ``agents/prompts/statement_literature.md``. Its task holds the
statement without its hints and the domain's name, and nothing else. It finds
out whether the question is answered, which bounds are the best known, and
what the standard definitions of the statement's terms are, downloads every
text that is open to read into ``notes/sources/<d>/``, and writes a report
there, ``<question>_literature.md``.

The run is a scout's kind of run (``scout.search``): it commits nothing, it
changes nothing outside ``notes/sources/<d>/``, and its record is kept in
``runs/<run id>/`` with a copy of the report. Before it starts, the statement
without its hints is written beside the report, ``<question>_statement.md``:
the two files are the source of a Setup that is made for the statement
(``source``), in place of a paper.

What the report says
====================

``read_report`` reads three things from the report, and lists what is wrong
with it:

*   whether the question is answered, from the line ``ANSWERED:`` that
    starts the section "Answered". An answered question is not modelled.
*   the best lower bound and the best upper bound known, each one a
    paragraph with its source and a link to it, which go into the list of
    open questions as they are (``statement.register``). A side may say
    ``NONE_KNOWN``, and both say ``NO_VALUE`` for a question that asks for a
    proof, a refutation or an instance.

The report has problems if it lacks a section of ``SECTIONS``, if its line
``ANSWERED:`` is missing or says neither yes nor no, and if a bound names no
source with a link or holds a formula that the site cannot show.
"""

from collections.abc import Mapping
import dataclasses
import pathlib
import re

from loopgt.launcher import runner
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import scout
from loopgt.records import formulas
from loopgt.records import questions
from loopgt.records import statement

PROMPT = 'agents/prompts/statement_literature.md'
ANSWERED = 'Answered'
LOWER = 'Lower bound'
UPPER = 'Upper bound'
# The sections of the report, as level-2 headings.
SECTIONS = (ANSWERED, LOWER, UPPER, 'Definitions', 'Sources',
            'To fetch by hand')
# What a side says that has no published bound.
NONE_KNOWN = statement.NO_BOUND
# What both sides say for a question that asks for no value.
NO_VALUE = 'None: the question asks for no value.'

_VERDICT = re.compile(r'ANSWERED:[ \t]*(yes|no)', re.IGNORECASE)


@dataclasses.dataclass(frozen=True)
class Report:
    """What a report says.

    Attributes:
        answered: Whether the question is answered, or None if the report
            does not say.
        lower: The best lower bound known, as the list of open questions
            states it: a paragraph with its source, ``NONE_KNOWN`` or
            ``NO_VALUE``; '' if the report's section cannot be used.
        upper: The same for the upper bound.
        problems: What is wrong with the report.
    """
    answered: bool | None
    lower: str
    upper: str
    problems: tuple[str, ...]


@dataclasses.dataclass(frozen=True)
class Literature:
    """What a search of the literature left behind.

    Attributes:
        run_id: The Reviewer's run.
        domain: The domain.
        question: The question's id.
        report: The report, ``notes/sources/<d>/<question>_literature.md``.
        kept: Its copy in the run directory, or '' if the run wrote none.
        fetched: The files that the run added to ``notes/sources/<d>/`` or
            changed there, but the report.
        found: What the report says, or None if the run wrote none.
        problems: What is wrong: with the run, and with its report.
        voided: Whether the run was voided.
        run_problems: What is wrong with the run alone, among them that it
            wrote no report. The report of such a run is not to be trusted,
            whatever it says.
    """
    run_id: str
    domain: str
    question: str
    report: str
    kept: str
    fetched: tuple[str, ...]
    found: Report | None
    problems: tuple[str, ...]
    voided: bool
    run_problems: tuple[str, ...] = ()


def report_path(domain: str, question: str) -> str:
    """Returns the path of a question's report, from the root."""
    return f'{scout.directory(domain)}/{question}_literature.md'


def statement_path(domain: str, question: str) -> str:
    """Returns the path of a statement without its hints, from the root: the
    copy that the agents read before the question is listed. It has the name
    of the one that the repository keeps (``statement.path``)."""
    return f'{scout.directory(domain)}/{statement.file_name(question)}'


def source(domain: str, question: str) -> str:
    """Returns what the agents of a Setup made for a statement are given as
    its source: the statement without its hints, and the report."""
    return (f"the owner's statement of a question, "
            f'{statement_path(domain, question)}, and the report on its '
            f'literature, {report_path(domain, question)}, with the texts '
            'that the report names, which are beside it')


def _bound(text: str, title: str) -> tuple[str, list[str]]:
    """Reads one side: the bound as the list states it, and its problems."""
    section = (claim_review.section(text, title) or '').strip()
    for known in (NONE_KNOWN, NO_VALUE):
        if section.rstrip('.').casefold() == known.rstrip('.').casefold():
            return known, []
    if not section:
        return '', [
            f'its section "{title}" is empty: a side without a bound says '
            f'"{NONE_KNOWN}"'
        ]
    problems = []
    if not questions.has_link(section):
        problems.append(
            f'its section "{title}" names no source with a DOI, an arXiv id '
            f'or a link, and is not the line "{NONE_KNOWN}"')
    problems += [
        f'its section "{title}": {problem}'
        for problem in formulas.problems(section)
    ]
    return ('' if problems else section), problems


def read_report(text: str) -> Report:
    """Reads a report (module docstring).

    Args:
        text: The report.
    """
    problems = [
        f'it has no section "{title}"' for title in SECTIONS
        if claim_review.section(text, title) is None
    ]
    answered = None
    lines = [
        line.strip()
        for line in (claim_review.section(text, ANSWERED) or '').splitlines()
        if line.strip()
    ]
    verdict = _VERDICT.fullmatch(lines[0]) if lines else None
    if verdict is not None:
        answered = verdict[1].lower() == 'yes'
    elif claim_review.section(text, ANSWERED) is not None:
        problems.append(f'its section "{ANSWERED}" does not start with the '
                        'line "ANSWERED: yes" or "ANSWERED: no"')
    lower, lower_problems = _bound(text, LOWER)
    upper, upper_problems = _bound(text, UPPER)
    if (lower == NO_VALUE) != (upper == NO_VALUE):
        problems.append(
            f'one side says "{NO_VALUE}" and the other does not: a question '
            'asks for a value or it does not')
    present = [
        problem for title, found in ((LOWER, lower_problems), (UPPER,
                                                               upper_problems))
        if claim_review.section(text, title) is not None for problem in found
    ]
    return Report(answered, lower, upper, tuple(problems + present))


def task(domain: str, found: statement.Statement) -> str:
    """Returns the Reviewer's task for the search.

    Args:
        domain: The domain.
        found: The statement. Its hints are left out.
    """
    folder = scout.directory(domain)
    report = report_path(domain, found.question_id)
    return '\n\n'.join([
        f'Domain: {domain}. This run is a search of the literature, not a '
        f'review: follow {PROMPT} in place of the procedure of your role '
        f'file. The owner asks the question `{found.question_id}` in a '
        'statement, which ends this task.',
        'Nobody is watching this run, so do not ask questions: decide, and say '
        f'in the report what you decided. {pipeline.FOREGROUND}',
        f'Write nothing but the texts you fetch and the report {report}, all '
        f'in {folder}/, and keep scripts and scratch files in your run '
        f'directory. Read nothing under notes/ but {folder}/, and nothing '
        'under runs/ but your run directory. Commit nothing and switch to no '
        'other branch: if anything else in the work tree changes, the search '
        'has problems.',
        "The owner's statement follows, up to the end of this task.\n\n" +
        found.public().strip(),
    ])


def write_statement(root: pathlib.Path, domain: str,
                    found: statement.Statement) -> None:
    """Writes a statement without its hints beside its report
    (``statement_path``), where the agents of the search and of the Setup
    read it."""
    public = root / statement_path(domain, found.question_id)
    public.parent.mkdir(parents=True, exist_ok=True)
    public.write_text(found.public(), encoding='utf-8')


def search(root: pathlib.Path,
           domain: str,
           found: statement.Statement,
           options: scout.ScoutOptions = scout.ScoutOptions(),
           environ: Mapping[str, str] | None = None,
           executor: runner.Executor = runner.run_subprocess,
           git_runner: delivery.Runner = delivery.run_subprocess,
           log: pipeline.Log = pipeline.log_to_stderr) -> Literature:
    """Has a Reviewer search the literature of a statement, and commits
    nothing.

    Args:
        root: Repository root.
        domain: The domain, which need not exist.
        found: The statement.
        options: The run flags.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        git_runner: Replaces git in tests.
        log: Receives progress lines.

    Returns:
        The outcome. With problems, the report may be missing or wrong.

    Raises:
        backends.BackendError: If no backend can be chosen for the Reviewer,
            or it cannot serve the settings.
        run_record.RunRefusedError: If the run is refused, for example because
            the frozen files changed, or ``options.bot`` is set and the bot
            is not set up or gets no token.
        run_record.AgentNotFoundError: If the agent does not start.
    """
    name = found.question_id
    write_statement(root, domain, found)
    log(f'{domain}: search of the literature of the question {name}')
    left = scout.search(root, domain,
                        pathlib.PurePosixPath(report_path(domain, name)).name,
                        task(domain, found), options, environ, executor,
                        git_runner, log)
    problems = list(left.problems)
    read = None
    if left.kept:
        read = read_report((root / left.report).read_text(encoding='utf-8',
                                                          errors='replace'))
        problems += [f'{left.report}: {problem}' for problem in read.problems]
    return Literature(run_id=left.run_id,
                      domain=domain,
                      question=name,
                      report=left.report,
                      kept=left.kept,
                      fetched=left.fetched,
                      found=read,
                      problems=tuple(problems),
                      voided=left.voided,
                      run_problems=left.problems)
