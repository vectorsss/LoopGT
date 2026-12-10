"""A paper that starts from a statement: ``auto-paper --statement``.

``auto-paper <d> --statement <file>`` takes a question that its owner wrote
down (``loopgt.records.statement``) to its sealed challenge and, with
``--auto-solve``, to its solutions. It has no paper to formalise. It runs on
the branch of a paper and through the stages of ``paper``, with these
differences:

1.  Before the first stage, a Reviewer searches the literature of the
    statement (``literature``). If the question is answered, or the report
    has problems, the paper stops and nothing is modelled.
2.  ``setup``: a domain whose Setup is sealed or frozen keeps it, and the
    statement is a question on a model that exists. Otherwise the Modeler
    writes a Setup for the statement. Its source is the statement without
    its hints and the report (``literature.source``), and its calibration
    targets are known facts about the definitions, since a statement has no
    theorems of its own (``setup.STATEMENT_NOTE``).
3.  ``survey``: no survey runs. The question joins the list of open
    questions as its owner states it, with the bounds of the report
    (``statement.register``), on an ``agent/`` branch that is merged as a
    stage of the kind ``survey``: for the gate it is what a survey's stage
    is, a change of the domain's open questions and, in its last commit, of
    the model's record of runs, which gets the run of the search. The same
    commit that lists the question holds its statement without the hints,
    where the domain keeps it (``statement.path``): the gate lets a
    statement enter with its question, and the paper's record and report
    name that file from then on (``paper_record.named_source``).
4.  ``challenges`` and ``solve`` take the statement's question and no other
    question of the domain (``paper_record.statement_question``).
5.  No research follows: the paper ends with ``solve``.

The paper keeps the statement's file, as it keeps a source
(``paper_record.State.statement``), so the same command without
``--statement`` goes on, and a paper takes one statement, whose id no list
has yet. Running the command again does not search again: the report of an
earlier attempt is read again, also after its owner corrected it by hand;
deleting the report has the next run search again. A search whose run has
problems of its own, such as a run that failed or changed a file outside
``notes/sources/``, counts for nothing: its report is removed, a copy stays
in the run's directory, and the next run searches again.

No agent before the Solvers is given the hints: their tasks hold the
statement without them and never name the owner's file. Nothing gives the
hints to the Solvers yet either. The tasks name the copy beside the report,
under ``notes/``, which is there before the question is listed; the kept
statement has its name and its text.
"""

import datetime
import pathlib
from typing import Any

from loopgt.core import paths
from loopgt.pipelines import delivery
from loopgt.pipelines import literature
from loopgt.pipelines import paper_record
from loopgt.pipelines import pipeline
from loopgt.pipelines import scout
from loopgt.records import frontier
from loopgt.records import questions
from loopgt.records import statement
from loopgt.records import unit_runs

# The kind of the stage that lists the question (module docstring).
_KIND = 'survey'


def read(root: pathlib.Path, file: str) -> tuple[str, statement.Statement]:
    """Reads a statement file.

    Args:
        root: Repository root.
        file: The file, relative to the working directory or absolute. It
            lies in the repository, in ``notes/`` for example, so that a
            later run finds it again.

    Returns:
        Its path from the root, and the statement.

    Raises:
        PipelineError: If it lies outside the repository, cannot be read or
            is no statement (``statement.parse``).
    """
    path = pathlib.Path(file).resolve()
    if not path.is_relative_to(root.resolve()):
        raise pipeline.PipelineError(
            f'{file} is outside the repository: copy it to notes/ first')
    try:
        found = statement.parse(path.name, path.read_text(encoding='utf-8'))
    except (OSError, UnicodeDecodeError) as error:
        raise pipeline.PipelineError(
            f'cannot read the statement in {file}: {error}') from error
    except statement.StatementError as error:
        raise pipeline.PipelineError(str(error)) from error
    return path.relative_to(root.resolve()).as_posix(), found


def require_unlisted(repository: delivery.Repository, root: pathlib.Path,
                     domain: str, found: statement.Statement) -> None:
    """Refuses a statement whose id a list has, before its paper opens.

    A paper opens on the default branch, whose lists are those of every
    paper merged so far. On the branch of a paper that goes on, nothing is
    checked: the paper may have listed the question itself.

    Raises:
        PipelineError: If a register, or the domain's list, has the id.
    """
    if repository.branch() != delivery.DEFAULT_BRANCH:
        return
    try:
        statement.require_new(root, domain, found.question_id)
    except (statement.StatementError, questions.QuestionsError) as error:
        raise pipeline.PipelineError(str(error)) from error


def enter(paper: Any, file: str, found: statement.Statement) -> None:
    """Makes a paper the paper of a statement, or goes on with it.

    Args:
        paper: The paper (``paper._Paper``).
        file: The statement's file, from the root.
        found: The statement.

    Raises:
        PipelineError: If the paper has a source, or another statement.
    """
    state = paper.state
    entry = state.statement
    if entry is None and (state.source or paper_record.merged_stages(
            paper.repository, paper.branch)):
        raise pipeline.PipelineError(
            f'{paper.branch} is the paper of a source: a statement starts a '
            'paper of its own, from main')
    if entry is not None and entry.get('question') != found.question_id:
        raise pipeline.PipelineError(
            f'{paper.branch} is the paper of the question '
            f'{entry.get("question")}, not of {found.question_id}: a paper '
            'takes one statement')
    state.statement = {
        'file': file,
        'question': found.question_id,
        'literature': (entry or {}).get('literature'),
    }
    state.source = literature.statement_path(paper.domain, found.question_id)
    paper.save()


def _statement(paper: Any) -> statement.Statement:
    """Reads the paper's statement again from its file."""
    return read(paper.root, str(paper.root / paper.state.statement['file']))[1]


def _registered(paper: Any) -> bool:
    """Whether the paper's branch has the question in the domain's register.

    ``require_unlisted`` refuses a statement whose id a list had before
    the paper opened, so the paper put it there.
    """
    paper.home()
    name = paper.state.statement['question']
    return name in questions.all_registers(paper.root).get(paper.domain, {})


def _report(paper: Any) -> literature.Report | None:
    """Reads the report of the search that an earlier attempt made; None if
    none searched, or the report is gone."""
    entry = paper.state.statement
    path = paper.root / literature.report_path(paper.domain, entry['question'])
    if not entry.get('literature') or not path.is_file():
        return None
    return literature.read_report(
        path.read_text(encoding='utf-8', errors='replace'))


def _search(paper: Any) -> literature.Report | None:
    """Runs the search, and notes its run; returns what its report says."""
    options = paper.options
    outcome = literature.search(paper.root,
                                paper.domain,
                                _statement(paper),
                                scout.ScoutOptions(
                                    permission=options.permission,
                                    allow_unlocked=options.allow_unlocked,
                                    bot=options.bot),
                                environ=paper.environ,
                                executor=paper.executor,
                                git_runner=paper.git_runner,
                                log=paper.log)
    paper.record_runs(f'{_KIND} {paper.domain}', [outcome.run_id])
    if outcome.voided:
        paper.voided = True
    if outcome.run_problems or outcome.found is None:
        # The report of such a run is not the question's report: left in
        # place, the next run would read it and never search again.
        report = paper.root / outcome.report
        if report.is_file():
            report.unlink()
        raise paper_record.Stop(
            f'the search of the literature of {outcome.question} has '
            'problems:\n  ' + '\n  '.join(outcome.run_problems) +
            '\nIts report counts for nothing' +
            (f'; a copy is {outcome.kept}' if outcome.kept else '') +
            '. Run auto-paper again to search again')
    paper.state.statement['literature'] = outcome.run_id
    paper.save()
    return outcome.found


def literature_stage(paper: Any) -> None:
    """Searches the literature of the paper's statement, once (module
    docstring).

    Raises:
        Stop: If the search or its report has problems, or the question is
            answered.
    """
    if _registered(paper):
        return
    name = paper.state.statement['question']
    # The agents of the Setup read this copy, also when no search runs now.
    literature.write_statement(paper.root, paper.domain, _statement(paper))
    report = literature.report_path(paper.domain, name)
    found = _report(paper)
    if found is None:
        paper.check_budget()
        found = _search(paper)
    if found.problems or found.answered is None:
        raise paper_record.Stop(
            f'the report on the literature of {name} has problems:\n  ' +
            '\n  '.join(found.problems) + f'\nCorrect {report} by hand, or '
            'delete it to search again, and run auto-paper again')
    if found.answered:
        raise paper_record.Stop(
            f'the literature answers the question {name}, so nothing is '
            f'modelled: see the section "{literature.ANSWERED}" of {report}')


def setup_source(paper: Any) -> str | None:
    """Returns what the agents of the Setup are given as its source, for a
    paper of a statement; None for another paper."""
    name = paper_record.statement_question(paper.state)
    return literature.source(paper.domain, name) if name else None


def _record_search(paper: Any) -> None:
    """Adds the run of the search to the domain's record of runs, in a
    commit of its own: the gate takes a model's record of runs in the last
    commit of a stage only."""
    domain = paper.domain
    unit_dir = f'{paths.DOMAINS_DIR}/{domain}'
    try:
        added = unit_runs.record_runs(
            paper.root, unit_dir,
            [(run, None) for run in unit_runs.with_descendants(
                paper.root, [paper.state.statement['literature']])])
    except unit_runs.RunsError as error:
        paper.log(f'{domain}: {unit_runs.FILE_NAME} not updated: {error}')
        return
    if added:
        paper.repository.commit(
            f'Record the search of the literature of {domain}\n\nThe '
            'pipeline adds the run to the record of runs of the model.',
            unit_runs.committed_paths(unit_dir))


def register_stage(paper: Any) -> None:
    """Lists the question of the paper's statement (module docstring).

    Raises:
        Stop: If the report is not there any more, or the question does not
            fit the list of open questions; nothing is merged then.
    """
    if _registered(paper):
        return
    domain, name = paper.domain, paper.state.statement['question']
    found = _report(paper)
    if found is None or found.problems or found.answered is not False:
        raise paper_record.Stop(
            f'{literature.report_path(domain, name)} is not there or has '
            'problems, so the question was not listed: run auto-paper again')
    asked = _statement(paper)
    repository = paper.repository
    branch = repository.free_name(
        f'{delivery.AGENT_PREFIX}{delivery.slug(domain)}-'
        f'{delivery.slug(name)}-statement-{delivery.stamp()}')
    repository.switch_new(branch)
    try:
        statement.register(paper.root, domain, asked, found.lower, found.upper,
                           datetime.datetime.now(datetime.timezone.utc).date(),
                           pipeline.numbers_elsewhere(repository))
    except (statement.StatementError, questions.QuestionsError) as error:
        paper.drop(branch)
        raise paper_record.Stop(
            f'the question {name} was not listed: {error}') from error
    kept = statement.keep(paper.root, domain, asked)
    repository.commit(
        f'List {name} from its statement\n\nIts owner states the question in '
        'a statement file, and a search of its literature gave the bounds. '
        'The statement is kept with it, without its hints.',
        [frontier.path(domain),
         questions.path(domain), kept])
    _record_search(paper)
    paper.merge(branch, f'{_KIND} {domain}', f'Merge the question {name}')
