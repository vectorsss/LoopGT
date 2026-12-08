"""What a paper will take, estimated before it starts.

``auto-paper <d> --estimate`` starts no agent and changes nothing. It
counts what the paper would run with the options given, after the profile
(``profiles``), and prices each part by the papers that the repository
records (``domains/*/paper_runs/``, ``paper_runs``):

*   **Averages** (``averages``): for each kind of stage, the weighted tokens
    (``budget.weighted``) and the minutes of the runs of one stage, over
    every stage of that kind that a record holds. A stage is a line of the
    record: the Setup, the calibration and a survey are one each, a
    challenge is one per question, a research candidate one per line, and
    the Solvers of one challenge one, counted per Solver and round, since
    their number and their rounds are options.
*   **The plan** (``plan``): the Setup and the calibration if the Setup is
    not sealed yet, a survey if the domain has no list of open questions or
    ``--survey`` asks for one, a challenge for each open question without a
    sealed one up to ``--challenges``, Solvers on each challenge sealed or to
    be sealed, and ``--candidates`` research candidates, up to ``--until``.
    Before the survey, the number of questions is unknown, and the plan
    takes the most that a recorded paper surveyed, capped by
    ``--challenges``.

It is a guide: a review that asks for another round, or a target that is
hard to prove, can double a challenge, and the minutes add up as if the
stages ran one after the other, as they do.
"""

import dataclasses
import datetime
import pathlib
from collections.abc import Mapping, Sequence

from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.pipelines import budget
from loopgt.pipelines import paper
from loopgt.pipelines import paper_record
from loopgt.records import frontier
from loopgt.records import paper_runs

SETUP, CALIBRATE, SURVEY = 'setup', 'calibrate', 'survey'
CHALLENGE, SOLVE, RESEARCH = 'challenge', 'solve', 'research'
# In the order the stages run, that of ``paper.UNTIL``.
KINDS = (SETUP, CALIBRATE, SURVEY, CHALLENGE, SOLVE, RESEARCH)
# What the Solvers of a record ran when its options do not say.
_SOLVERS, _ROUNDS = 2, 2


@dataclasses.dataclass(frozen=True)
class Average:
    """The cost of one stage of a kind, over the records.

    Attributes:
        stages: How many stages of the kind the records hold.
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
        count: How many stages of it, or Solvers times rounds times
            challenges for the Solvers.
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


def _scale(record: Mapping[str, object]) -> int:
    """The Solvers times the rounds of a record's options."""
    options = record.get('options')
    options = options if isinstance(options, dict) else {}
    solvers = options.get('solvers') or _SOLVERS
    rounds = options.get('solve_rounds') or _ROUNDS
    return int(solvers) * int(rounds)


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
            total[0] += _scale(record) if kind == SOLVE else 1
            total[1] += sum(
                budget.weighted(entry.get('tokens') or {}) for entry in entries)
            total[2] += sum(_minutes(entry) for entry in entries)
    return {
        kind: Average(int(stages), tokens / stages, minutes / stages)
        for kind, (stages, tokens, minutes) in totals.items()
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
    challenges = todo if limit is None else min(todo, max(
        limit - len(sealed), 0))
    solvers = options.solvers * options.solve_rounds
    solved = len(sealed) + challenges
    return {
        SETUP: (1 if new else 0, '' if new else 'sealed'),
        CALIBRATE: (1 if new else 0, '' if new else 'done with the Setup'),
        SURVEY: (1 if surveys else 0, '' if surveys else 'listed'),
        CHALLENGE: (challenges, note),
        SOLVE: (solved * solvers if options.auto_solve else 0,
                f'{solved} challenges, {options.solvers} Solvers at once, '
                f'{options.solve_rounds} round(s)'
                if options.auto_solve else 'no --auto-solve'),
        RESEARCH: (options.candidates, 'candidates'),
    }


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


def render(rows: Sequence[Row], domain: str) -> str:
    """The estimate as a table, with its total and what it rests on."""
    lines = [
        f'Estimate for the paper of {domain}, from the papers this '
        'repository records; no agent starts.', '',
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
