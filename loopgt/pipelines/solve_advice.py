"""Advice on the process between rounds of Solvers: one run that reads what
went wrong and writes notes for the Solvers to come.

Before a round, the scheduler (``solve``) may start one Advisor, a
Researcher that reads how the attempts since the last advice went: their
outcome, the problems that the scheduler recorded on them, and the lines
that end each run (``agents/prompts/solve_advice.md``). It writes a few
notes on the process, such as "three attempts failed at the same Lean API;
use X" or "attempts change files outside the solution's folder", and every
later brief of the challenge has them.

When
====

Notes help only where something went wrong and a Solver comes after it. A
round starts with an Advisor if an attempt ran and did not hold that no
Advisor has read (``wanted``). So the first round of a challenge has none,
a round has none while every attempt since the last advice held, nothing
runs after the last round, and a command that is run again on the
challenge starts with one if the last round left such an attempt.

The advice
==========

The Advisor writes ``advice.json`` (``NAME``) in its run's directory and
nothing else::

    {"notes": ["..."], "suggestions": ["..."]}

``notes`` are the notes that the Solvers get from now on, a few short ones
(``parse``). They replace the notes of the challenge and are not added to
them: the Advisor reads the notes in force and repeats those that still
hold. ``suggestions`` are lessons that reach beyond the challenge, for the
owner, who decides what enters the review examples or a role.

The notes of a challenge are kept beside its attempts, in
``runs/solve/<domain>@<question>.advice.md`` (``path``), which is not
committed, one note a line. A brief reads that file (``notes``), with an
Advisor or without one, so a person may edit it between two runs of the
command; the next advice replaces what it holds. The suggestions are
appended to ``notes/advisor_suggestions.md`` (``SUGGESTIONS``), which is not
committed either.

The boundary
============

The Advisor is about the process: the tools, the rules that an attempt is
checked by, the use of a run's time. It gives no opinion on the mathematics
and calls no route promising or dead, which is the planner's
(``solve_planning``). Nothing checks that: the scheduler checks the form of
the advice (``parse``) and nothing of its content. A note is advice to a
Solver, not an order, and what holds is decided on each attempt, by Lean
(``solve``, "Checking"). Bad notes cost runs and prove nothing wrong.

The run works in a fresh work tree of the base, which goes when it ends. An
Advisor that does not start or fails, or whose advice does not pass the
check, is logged: the notes in force stay, the round runs, and the next
round asks again.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import datetime
import json
import pathlib

from loopgt.core import challenges
from loopgt.core import paths
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions

PROMPT = 'agents/prompts/solve_advice.md'
# What the Advisor writes in its run's directory.
NAME = 'advice.json'
# The Researcher plays the Advisor: it drives the loop and proves nothing
# itself.
ADVISOR_ROLE = 'researcher'
# Where the suggestions for the owner go: scratch notes, not committed.
SUGGESTIONS = 'notes/advisor_suggestions.md'
# The most notes and suggestions that an advice may hold, and the longest of
# each, in characters: the notes go into every later Solver's task.
MOST_NOTES = 5
MOST_SUGGESTIONS = 3
_LONGEST_NOTE = 400
_LONGEST_SUGGESTION = 800
# The longest account of the problems of one attempt in the Advisor's task:
# the output of an audit can be long.
_LONGEST_PROBLEMS = 1500
_SUFFIX = '.advice.md'
# The outcome of an attempt that held (``solve.VERIFIED``).
_VERIFIED = 'verified'
_BULLETS = ('*', '-')


@dataclasses.dataclass(frozen=True)
class Advice:
    """What an Advisor wrote.

    Attributes:
        notes: The notes that the Solvers get from now on.
        suggestions: The lessons for the owner.
    """
    notes: tuple[str, ...]
    suggestions: tuple[str, ...] = ()


def path(state: pathlib.Path) -> pathlib.Path:
    """Returns where the notes of a challenge are kept.

    Args:
        state: The file of the attempts on the challenge
            (``solve.state_path``).
    """
    return state.with_suffix(_SUFFIX)


def unread(attempts: Sequence[Mapping], seen: int) -> list[Mapping]:
    """The attempts that no Advisor has read.

    Args:
        attempts: The attempts on the challenge so far.
        seen: How many of them an Advisor has read.
    """
    return list(attempts[max(seen, 0):])


def wanted(attempts: Sequence[Mapping], seen: int) -> bool:
    """Whether a round is worth an Advisor (module docstring, "When").

    Args:
        attempts: The attempts on the challenge so far.
        seen: How many of them an Advisor has read.
    """
    # An attempt without a run did not start: no note would have saved it.
    return any(
        attempt.get('run_id') and attempt.get('outcome') != _VERIFIED
        for attempt in unread(attempts, seen))


def _cut(text: str, longest: int) -> str:
    """A text on one line, cut to ``longest`` characters."""
    text = ' '.join(text.split())
    return text if len(text) <= longest else text[:longest - 3] + '...'


def _attempt_lines(attempt: Mapping) -> list[str]:
    """What the Advisor's task says of one attempt."""
    lines = [
        f'*   Attempt {attempt.get("number") or "-"}, round '
        f'{attempt.get("round") or "-"}, `{attempt.get("side")}`, run '
        f'`{attempt.get("run_id") or "-"}`: {attempt.get("outcome")}' +
        (f', {attempt["value"]}' if attempt.get('value') else '') + '.'
    ]
    problems = '; '.join(attempt.get('problems') or ())
    if problems:
        lines.append('    *   Problems that the scheduler recorded: ' +
                     _cut(problems, _LONGEST_PROBLEMS))
    for key, label in (('said', 'ATTEMPT'), ('method', 'METHOD'),
                       ('obstacle', 'OBSTACLE'), ('searched', 'SEARCHED')):
        if attempt.get(key):
            lines.append(f'    *   `{label}`: {attempt[key]}')
    return lines


def task(challenge: challenges.Challenge, attempts: Sequence[Mapping],
         in_force: Sequence[str]) -> str:
    """Returns the Advisor's task.

    Args:
        challenge: The challenge.
        attempts: The attempts that no Advisor has read (``unread``).
        in_force: The notes that the Solvers get now (``notes``).
    """
    lines = [
        f'Advise the Solvers of the challenge `{challenge.unit}` on the '
        'process.', '', f'This run advises: follow `{PROMPT}`, not '
        '`agents/prompts/research_loop.md`. Develop no claim, prove '
        'nothing, start no other agent and change no file of this work '
        'tree.', '',
        'The attempts since the last advice, as the scheduler recorded them. '
        'The closing lines are the Solvers\' own, and nobody checked them:', ''
    ]
    for attempt in attempts:
        lines += _attempt_lines(attempt)
    if in_force:
        lines += [
            '', 'The notes that the Solvers get now, which yours replace:', '',
            *(f'*   {note}' for note in in_force)
        ]
    else:
        lines += ['', 'The Solvers get no notes yet.']
    lines += [
        '', f'Write the advice to {NAME} in your run directory '
        '(`LOOPGT_RUN_DIR`).'
    ]
    return '\n'.join(lines) + '\n'


def _texts(value: object, most: int, longest: int) -> list[str] | None:
    """A list of at most ``most`` non-empty texts of at most ``longest``
    characters each, on one line each and of characters that print, or
    None."""
    if not isinstance(value, list) or len(value) > most:
        return None
    found = []
    for entry in value:
        if not isinstance(entry, str) or not entry.strip():
            return None
        entry = ' '.join(entry.split())
        # A control character or half of a surrogate pair, which JSON lets
        # through, would not go into a file or a brief as it is.
        if len(entry) > longest or not entry.isprintable():
            return None
        found.append(entry)
    return found


def parse(advice: object) -> tuple[Advice | None, list[str]]:
    """Reads an advice and checks its form (module docstring, "The
    advice").

    Args:
        advice: What ``advice.json`` holds.

    Returns:
        The advice, None with a violation, and one message per violation:
        an advice that is no object with a list ``notes``, more notes or
        suggestions than an advice may hold, or one that is no text, is
        empty, is too long or holds a character that does not print.
        ``suggestions`` may be missing or null.
    """
    if not isinstance(advice, dict) or not isinstance(advice.get('notes'),
                                                      list):
        return None, ['the advice is not an object with a list "notes"']
    found = []
    noted = _texts(advice['notes'], MOST_NOTES, _LONGEST_NOTE)
    if noted is None:
        found.append(f'"notes" is not a list of at most {MOST_NOTES} texts '
                     f'of at most {_LONGEST_NOTE} characters each, all of '
                     'which print')
    raw = advice.get('suggestions')
    suggested = _texts([] if raw is None else raw, MOST_SUGGESTIONS,
                       _LONGEST_SUGGESTION)
    if suggested is None:
        found.append(
            f'"suggestions" is not a list of at most {MOST_SUGGESTIONS} '
            f'texts of at most {_LONGEST_SUGGESTION} characters each, all '
            'of which print')
    if found:
        return None, found
    return Advice(tuple(noted or ()), tuple(suggested or ())), []


def make(context: pipeline.Context, repository: delivery.Repository,
         challenge: challenges.Challenge, base: str,
         text: str) -> tuple[str | None, Advice | None]:
    """Runs the Advisor of a round and reads its advice.

    Args:
        context: The pipeline's context.
        repository: The repository.
        challenge: The challenge.
        base: The commit that the Solvers of the round start from.
        text: The Advisor's task (``task``).

    Returns:
        The Advisor's run, None if it did not start, and the advice, None
        if the run failed or its advice does not pass the check.
    """
    root = context.root
    try:
        with seal_solutions.fresh_tree(root, repository, base) as tree:
            record = pipeline.run_role(dataclasses.replace(context, root=tree),
                                       ADVISOR_ROLE, text)
            pipeline.keep_runs(tree, root, record.run_id)
    except pipeline.NOT_RUN as error:
        context.log(f'{challenge.unit}: no new advice for this round, since '
                    f'the Advisor did not run: {error}')
        return None, None
    if not record.ok:
        context.log(f'{challenge.unit}: no new advice for this round, since '
                    f'the Advisor\'s run {record.run_id} ended with status '
                    f'"{record.status}"')
        return record.run_id, None
    advice, found = parse(read(root, record.run_id))
    if found:
        context.log(f'{challenge.unit}: the advice of run {record.run_id} is '
                    'not used: ' + '; '.join(found))
    return record.run_id, advice


def read(root: pathlib.Path, run_id: str) -> object:
    """Returns the advice that an Advisor's run wrote, or None."""
    try:
        return json.loads(
            (root / paths.RUNS_DIR / run_id / NAME).read_text(encoding='utf-8'))
    except (OSError, ValueError, RecursionError):
        return None


def notes(file: pathlib.Path) -> list[str]:
    """Returns the notes in force for a challenge: the lines of its file
    that are items of a list, ``*`` or ``-`` and a space before the text,
    the first ``MOST_NOTES`` of them, each cut to the length that an advice
    may have. A person may have written the file, so a rule of Markdown,
    ``* * *``, is no note, and a byte that is no UTF-8 is read as a mark.

    Args:
        file: Where the notes are kept (``path``).
    """
    try:
        lines = file.read_text(encoding='utf-8-sig',
                               errors='replace').splitlines()
    except OSError:
        return []
    found = []
    for line in lines:
        line = line.strip()
        text = line[1:].strip()
        if (line[:1] in _BULLETS and line[1:2].isspace() and
                text.strip(''.join(_BULLETS) + ' ')):
            found.append(_cut(text, _LONGEST_NOTE))
    return found[:MOST_NOTES]


def write(file: pathlib.Path, unit: str, run_id: str,
          noted: Sequence[str]) -> None:
    """Replaces the notes of a challenge by those of an advice; with no
    note the file goes.

    Args:
        file: Where the notes are kept (``path``).
        unit: The challenge, ``<domain>@<question>``.
        run_id: The Advisor's run.
        noted: The notes.
    """
    if not noted:
        file.unlink(missing_ok=True)
        return
    file.parent.mkdir(parents=True, exist_ok=True)
    file.write_text('\n'.join([
        f'# Notes on the process for the Solvers of {unit}', '',
        f'Written by the Advisor\'s run {run_id} (`{PROMPT}`). Every later '
        f'brief of the challenge has the first {MOST_NOTES} items of this '
        'list, with an Advisor or without one, and the next Advisor replaces '
        'the list. One note a line.', '', *(f'*   {note}' for note in noted)
    ]) + '\n',
                    encoding='utf-8')


def suggest(root: pathlib.Path,
            unit: str,
            run_id: str,
            suggested: Sequence[str],
            today: datetime.date | None = None) -> None:
    """Appends the suggestions of an advice to the owner's file of them
    (``SUGGESTIONS``).

    Args:
        root: Repository root.
        unit: The challenge, ``<domain>@<question>``.
        run_id: The Advisor's run.
        suggested: The suggestions.
        today: The date to write. Defaults to today's.
    """
    if not suggested:
        return
    file = root / SUGGESTIONS
    file.parent.mkdir(parents=True, exist_ok=True)
    head = [] if file.exists() else [
        '# Suggestions of the Advisors', '',
        'Lessons that an Advisor of a round of Solvers thought worth keeping '
        f'beyond its challenge (`{PROMPT}`). An agent wrote each, and nobody '
        'checked it: the owner decides what enters the review examples or a '
        'role.'
    ]
    day = (today or datetime.date.today()).isoformat()
    with file.open('a', encoding='utf-8') as out:
        out.write('\n'.join([
            *head, '', f'## {day}: {unit}, run {run_id}', '', *(
                f'*   {entry}' for entry in suggested)
        ]) + '\n')
