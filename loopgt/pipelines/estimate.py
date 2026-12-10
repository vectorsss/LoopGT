"""What a paper will take, estimated before it starts.

``auto-paper <d> --estimate`` starts no agent and changes nothing. It
counts what the paper would run with the options given, after the profile
(``profiles``), and prices each part by the papers that the repository
records (``domains/*/paper_runs/``, ``paper_runs``):

*   **Averages** (``averages``): for each kind of stage, the weighted tokens
    (``budget.weighted``) and the minutes of the runs of one stage, over
    every stage of that kind that a record holds. A stage is a line of the
    record: the Setup, the calibration and a survey are one each, a
    challenge is one per question and a research candidate one per line.
    The Solvers are priced by the run, since their number and their rounds
    are options: a Solver's run with the runs it started, over every
    Solver's run of the record.
*   **The plan** (``plan``): the Setup and the calibration if the Setup is
    not sealed yet, a survey if the domain has no list of open questions or
    ``--survey`` asks for one, a challenge for each open question without a
    sealed one up to ``--challenges``, Solvers on each challenge sealed or to
    be sealed, and ``--candidates`` research candidates, up to ``--until``.
    Before the survey, the number of questions is unknown, and the plan
    takes the most that a recorded paper surveyed, capped by
    ``--challenges``. A round starts a Solver for each direction of a
    challenge at least (``solve.runs_a_round``); a challenge still to come
    counts as one of two directions.
*   **A statement** (``--statement``, ``paper_statement``): the search of
    its literature is priced as a survey, which no record prices lower; its
    one question gets the one challenge and the Solvers, and no research
    runs.

``auto-solve <question> --estimate`` prices the Solvers of that command on
one challenge in the same way (``solve_row``): the rounds it still has
from this commit, times the Solvers of a round.

It is a guide: a review that asks for another round, or a target that is
hard to prove, can double a challenge, one Solver's run can cost several
times the average, and the minutes add up as if the stages ran one after
the other, as they do.
"""

import dataclasses
import datetime
import pathlib
from collections.abc import Mapping, Sequence

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.pipelines import budget
from loopgt.pipelines import delivery
from loopgt.pipelines import paper
from loopgt.pipelines import paper_record
from loopgt.pipelines import pipeline
from loopgt.pipelines import solve
from loopgt.records import frontier
from loopgt.records import paper_runs
from loopgt.records import solution_records

SETUP, CALIBRATE, SURVEY = 'setup', 'calibrate', 'survey'
CHALLENGE, SOLVE, RESEARCH = 'challenge', 'solve', 'research'
# In the order the stages run, that of ``paper.UNTIL``.
KINDS = (SETUP, CALIBRATE, SURVEY, CHALLENGE, SOLVE, RESEARCH)
# The directions of a challenge that is still to come, or cannot be read.
_DIRECTIONS = 2


@dataclasses.dataclass(frozen=True)
class Average:
    """The cost of one stage of a kind, over the records.

    Attributes:
        stages: How many stages of the kind the records hold; for the
            Solvers, how many Solvers' runs.
        tokens: Weighted tokens of one stage, on average.
        minutes: Minutes of one stage, on average.
    """
    stages: int
    tokens: float
    minutes: float


@dataclasses.dataclass(frozen=True)
class Row:
    """One part of the plan.

    Attributes:
        kind: The kind of stage.
        count: How many stages of it, or how many Solvers' runs.
        tokens: Their weighted tokens, or None if no record prices them.
        minutes: Their minutes, or None likewise.
        note: What the count rests on.
    """
    kind: str
    count: float
    tokens: float | None
    minutes: float | None
    note: str = ''


def _minutes(entry: Mapping[str, object]) -> float:
    """The minutes of a run, from its record's times; 0 if they are not
    there."""
    try:
        started = datetime.datetime.fromisoformat(str(entry['started']))
        finished = datetime.datetime.fromisoformat(str(entry['finished']))
    except (KeyError, ValueError):
        return 0.0
    return max((finished - started).total_seconds() / 60, 0.0)


def _records(root: pathlib.Path) -> list[dict]:
    """Every record of a paper in the repository."""
    return [
        record for file in sorted((
            root / paths.DOMAINS_DIR).glob(f'*/{paper_runs.DIR_NAME}/*.json'))
        for record in [paper_runs.load(file)] if record
    ]


def _solver_runs(entries: Sequence[Mapping[str, object]]) -> int:
    """How many of some runs are a Solver's own. The runs that a Solver
    started, and the run of its round's planner, are part of what its run
    cost."""
    return sum(1 for entry in entries if entry.get('role') == solve.SOLVER_ROLE)


def _kinds(record: Mapping[str, object]) -> dict[str, Average]:
    """The cost of one stage of each kind in one record."""
    lines: dict[str, list[dict]] = {}
    for run in record.get('runs') or []:
        if isinstance(run, dict) and isinstance(run.get('entry'), dict):
            lines.setdefault(str(run.get('stage')), []).append(run['entry'])
    totals: dict[str, list[float]] = {}
    for line, entries in lines.items():
        kind = line.split(' ', 1)[0]
        if kind in KINDS:
            total = totals.setdefault(kind, [0.0, 0.0, 0.0])
            total[0] += _solver_runs(entries) if kind == SOLVE else 1
            total[1] += sum(
                budget.weighted(entry.get('tokens') or {}) for entry in entries)
            total[2] += sum(_minutes(entry) for entry in entries)
    return {
        kind: Average(int(stages), tokens / stages, minutes / stages)
        for kind, (stages, tokens, minutes) in totals.items()
        if stages
    }


def averages(root: pathlib.Path) -> dict[str, Average]:
    """The cost of one stage of each kind (module docstring), from the
    latest record that has the kind: the cost changes as the pipelines
    change, as when challenges gained their calibration. A kind that no
    record holds is missing."""
    found: dict[str, Average] = {}
    for record in sorted(_records(root),
                         key=lambda record: str(record.get('recorded'))):
        found.update(_kinds(record))
    return found


def _most_surveyed(root: pathlib.Path) -> int:
    """The most challenges that a recorded paper made."""
    return max([
        len({
            str(run.get('stage'))
            for run in record.get('runs') or []
            if isinstance(run, dict) and
            str(run.get('stage')).startswith(f'{CHALLENGE} ')
        })
        for record in _records(root)
    ] or [0])


def _until(options: paper.PaperOptions) -> int:
    """How many kinds of ``KINDS`` the options run: ``KINDS`` is in the
    order of ``paper.UNTIL``."""
    return paper.UNTIL.index(options.until) + 1


def _counts(root: pathlib.Path, domain: str,
            options: paper.PaperOptions) -> dict[str, tuple[float, str]]:
    """How many stages of each kind the paper would run (``plan``)."""
    new = (domain not in domains.list_names(root) or
           seal.level(root, domain) == seal.DRAFT)
    if options.statement:
        return _statement_counts(root, domain, options, new)
    listed = (root / frontier.path(domain)).is_file()
    surveys = not listed or bool(options.survey)
    limit = options.challenges
    if listed:
        open_ = paper_record.open_questions(root, domain)
        sealed = [
            question for question in open_
            if seal.level(root, f'{domain}@{question}') != seal.DRAFT
        ]
        # A question with no statement yet gets no challenge.
        unstated = paper_record.unstated_questions(root, domain)
        todo = len([q for q in open_ if q not in sealed and q not in unstated])
        note = f'{todo} open questions without a sealed challenge'
    else:
        sealed, todo = [], _most_surveyed(root)
        note = (f'the survey is still to come: {todo}, the most that a '
                'recorded paper made')
    to_come = todo if limit is None else min(todo, max(limit - len(sealed), 0))
    solved = len(sealed) + to_come
    a_round = (sum(
        _runs_a_round(root, domain, question, options.solvers)
        for question in sealed) + to_come * max(options.solvers, _DIRECTIONS))
    return {
        SETUP: (1 if new else 0, '' if new else 'sealed'),
        CALIBRATE: (1 if new else 0, '' if new else 'done with the Setup'),
        SURVEY: (1 if surveys else 0, '' if surveys else 'listed'),
        CHALLENGE: (to_come, note),
        SOLVE: (a_round * options.solve_rounds if options.auto_solve else 0,
                f'{solved} challenges, {options.solvers} Solvers at once and '
                'one for each direction at least, '
                f'{options.solve_rounds} round(s)'
                if options.auto_solve else 'no --auto-solve'),
        RESEARCH: (options.candidates, 'candidates'),
    }


def _statement_counts(root: pathlib.Path, domain: str,
                      options: paper.PaperOptions,
                      new: bool) -> dict[str, tuple[float, str]]:
    """The counts of a paper that starts from a statement: one search of the
    literature, one question, no research."""
    question = pathlib.PurePath(options.statement or '').stem
    sealed = seal.level(root, f'{domain}@{question}') != seal.DRAFT
    a_round = (_runs_a_round(root, domain, question, options.solvers)
               if sealed else max(options.solvers, _DIRECTIONS))
    return {
        SETUP: (1 if new else 0, 'for the statement' if new else 'sealed'),
        CALIBRATE: (1 if new else 0, '' if new else 'done with the Setup'),
        SURVEY:
            (0 if sealed else 1, 'the question has its challenge' if sealed else
             'no survey: the search of the literature of the statement, '
             'priced as a survey'),
        CHALLENGE: (0 if sealed else 1, f'the question {question}'),
        SOLVE: (a_round * options.solve_rounds if options.auto_solve else 0,
                f'1 challenge, {options.solvers} Solvers at once and one for '
                f'each direction at least, {options.solve_rounds} round(s)'
                if options.auto_solve else 'no --auto-solve'),
        RESEARCH: (0, 'none for a statement'),
    }


def _runs_a_round(root: pathlib.Path, domain: str, question: str,
                  solvers: int) -> int:
    """How many Solvers a round starts on a sealed challenge."""
    try:
        return solve.runs_a_round(challenges.load(root, domain, question),
                                  solvers)
    except challenges.ChallengeError:
        return max(solvers, _DIRECTIONS)


def plan(root: pathlib.Path, domain: str,
         options: paper.PaperOptions) -> list[Row]:
    """The parts of a paper with the options of ``paper.PaperOptions``,
    each with its estimate (module docstring)."""
    found = averages(root)
    counts = _counts(root, domain, options)
    rows = []
    for kind in KINDS[:_until(options)]:
        count, note = counts[kind]
        average = found.get(kind)
        # Solvers run at once: the time of a round is one Solver's.
        wall = options.solvers if kind == SOLVE and options.solvers else 1
        rows.append(
            Row(kind, count, average.tokens * count if average else None,
                average.minutes * count / wall if average else None, note))
    return rows


def solve_row(root: pathlib.Path,
              challenge: challenges.Challenge,
              solvers: int,
              rounds: int,
              done: int = 0) -> Row:
    """The Solvers of ``auto-solve`` on one challenge, with their estimate
    (module docstring).

    Args:
        root: Repository root.
        challenge: The challenge.
        solvers: How many Solvers run at once.
        rounds: How many rounds the challenge gets from this commit,
            counting those run before.
        done: How many of them it has had.
    """
    left = max(rounds - done, 0)
    a_round = solve.runs_a_round(challenge, solvers)
    count = a_round * left
    average = averages(root).get(SOLVE)
    note = (f'{left} round(s) of {a_round} Solver(s), {solvers} at once, on '
            f'{", ".join(solve.directions(challenge))}' +
            (f'; {done} round(s) ran before' if done else ''))
    return Row(SOLVE, count, average.tokens * count if average else None,
               average.minutes * count / solvers if average else None, note)


# What ``auto-solve --estimate --orchestrator`` adds to the estimate.
ORCHESTRATED = (
    '\nWith --orchestrator the steps are the Orchestrator\'s to choose from '
    'the menu, so the table above is what the default policy would take and '
    'no prediction: it may stop earlier, split a round otherwise, or add an '
    'Advisor, a planner or one literature search before a round, and each '
    'of its decisions is one short run more. What bounds the command is '
    '--budget.')


def of_auto_solve(root: pathlib.Path,
                  question: str,
                  solvers: int,
                  rounds: int,
                  git_runner: delivery.Runner = delivery.run_subprocess,
                  planning: bool = False,
                  advisor: bool = False) -> str:
    """Returns what ``auto-solve <question> --estimate`` prints.

    Args:
        root: Repository root.
        question: The question of the challenge.
        solvers: How many Solvers run at once.
        rounds: How many rounds the challenge gets from HEAD, counting
            those run before.
        git_runner: Replaces git in tests.
        planning: The rounds that are worth a plan start with a planner
            (``solve``, "Planning").
        advisor: The rounds that follow an attempt that did not hold start
            with an Advisor (``solve``, "Advice").

    Raises:
        PipelineError: If no register has the question, or its challenge
            cannot be read.
    """
    try:
        domain = solution_records.find_domain(root, question)
        challenge = challenges.load(root, domain, question)
    except (solution_records.SolutionRecordsError,
            challenges.ChallengeError) as error:
        raise pipeline.PipelineError(str(error)) from error
    base = delivery.Repository(root, git_runner).git('rev-parse', 'HEAD')
    done = solve.rounds_run(root, challenge.unit, base)
    planned = solve.rounds_planned(root, challenge, base, solvers,
                                   rounds) if planning else 0
    advised = solve.rounds_advised(root, challenge, base,
                                   rounds) if advisor else 0
    return render_solve(root, solve_row(root, challenge, solvers, rounds, done),
                        challenge.unit, planned, advised)


def render_solve(root: pathlib.Path,
                 row: Row,
                 unit: str,
                 planned: int = 0,
                 advised: int = 0) -> str:
    """The estimate of ``auto-solve`` on a challenge, with what it rests
    on; ``planned`` of its rounds start with a planner, and ``advised`` of
    them, at most, with an Advisor."""
    lines = [
        f'Estimate for the Solvers on {unit}, from the papers this '
        'repository records; no agent starts.', '', *_table([row]), ''
    ]
    average = averages(root).get(SOLVE)
    if average:
        lines.append(
            f'A Solver\'s run, with the runs it started, took '
            f'{budget.show(average.tokens)} tokens, weighted, and '
            f'{_hours(average.minutes)} on average over the {average.stages} '
            'of the latest paper that recorded any. One run can take several '
            'times that.')
    else:
        lines.append('No paper in this repository records a Solver\'s run.')
    if planned:
        lines += [
            '', f'With planning, {planned} of the round(s) start with one '
            'more run, a planner\'s. The count leaves it out, and the tokens '
            'hold it only if the paper that the average is of had planners '
            '(docs/agents.md, "Solvers in parallel").'
        ]
    if advised:
        lines += [
            '', f'With the Advisor, at most {advised} of the round(s) start '
            'with one more run, an Advisor\'s: a round has one only after an '
            'attempt that did not hold. The count and the tokens leave it '
            'out.'
        ]
    return '\n'.join(lines) + '\n'


def _table(rows: Sequence[Row]) -> list[str]:
    """The rows of an estimate as the lines of a table."""
    lines = [
        '| Stage | Count | Tokens (weighted) | Time | Note |',
        '|---|---|---|---|---|'
    ]
    for row in rows:
        lines.append(
            f'| {row.kind} | {row.count:g} | ' +
            (budget.show(row.tokens) if row.tokens is not None else 'no record'
            ) + ' | ' +
            (_hours(row.minutes) if row.minutes is not None else 'no record') +
            f' | {row.note} |')
    return lines


def render(rows: Sequence[Row], domain: str) -> str:
    """The estimate as a table, with its total and what it rests on."""
    lines = [
        f'Estimate for the paper of {domain}, from the papers this '
        'repository records; no agent starts.', '', *_table(rows)
    ]
    tokens = sum(row.tokens or 0 for row in rows)
    minutes = sum(row.minutes or 0 for row in rows)
    lines += [
        '', f'Total: about {budget.show(tokens)} tokens, weighted, and '
        f'{_hours(minutes)}. A review that asks for another round, or a target '
        'that is hard to prove, can double a challenge (docs/agents.md, '
        '"Profiles").'
    ]
    return '\n'.join(lines) + '\n'


def _hours(minutes: float) -> str:
    """Minutes as hours and minutes."""
    whole = round(minutes)
    return f'{whole // 60} h {whole % 60:02d} min' if whole >= 60 else (
        f'{whole} min')
