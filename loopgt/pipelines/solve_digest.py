"""The digest of the rounds on one challenge: what whoever decides the next
step reads (``solve``, "Steps"; ``orchestrator``).

It is written from the record of the task and from nothing else: the
challenge and where its files are, the best that stands in each direction,
how many rounds are run and what is left of the cap, every attempt with its
outcome, the problems that the checks recorded and the lines that ended its
run, the notes in force, the findings of a literature search, and the steps
so far with who decided each and why.

The closing lines of an attempt are the Solver's own, and nobody checked
them; the digest says so. It gives no opinion and ranks nothing.
"""

from collections.abc import Mapping, Sequence
import dataclasses

from loopgt.core import challenges
from loopgt.pipelines import budget
from loopgt.pipelines import solve_briefs

# The longest account of the problems of one attempt, and of one result of
# a step, in characters: the output of an audit can be long.
_LONGEST_PROBLEMS = 600
_LONGEST_RESULT = 300


@dataclasses.dataclass(frozen=True)
class View:
    """What a digest is written from.

    Attributes:
        challenge: The challenge.
        directions: Its directions.
        best: The best of each direction (``solve``).
        proofs: The informal result that stands in each direction.
        attempts: Every attempt on the challenge, in the order they ran.
        steps: The steps of the task so far.
        notes: The notes in force for the Solvers.
        findings: What a literature search found, as lines.
        rounds: How many rounds ran from the commit of the task.
        most_rounds: How many rounds the task may run from it.
        solvers: How many Solvers run at once, at most.
        used: The weighted tokens that this invocation used.
        cap: Its cap, or None.
    """
    challenge: challenges.Challenge
    directions: Sequence[str]
    best: Mapping[str, dict]
    proofs: Mapping[str, dict]
    attempts: Sequence[Mapping]
    steps: Sequence[Mapping]
    notes: Sequence[str]
    findings: Sequence[str]
    rounds: int
    most_rounds: int
    solvers: int
    used: float
    cap: int | None


def _cut(text: str, longest: int) -> str:
    """A text on one line, cut to ``longest`` characters."""
    text = ' '.join(text.split())
    return text if len(text) <= longest else text[:longest - 3] + '...'


def _attempt_lines(attempt: Mapping) -> list[str]:
    """What the digest says of one attempt."""
    family = f', family "{attempt["family"]}"' if attempt.get('family') else ''
    lines = [
        f'*   Attempt {attempt.get("number") or "-"}, round '
        f'{attempt.get("round") or "-"}, `{attempt.get("side")}`{family}, '
        f'run `{attempt.get("run_id") or "-"}`: {attempt.get("outcome")}' +
        (f', {attempt["value"]}' if attempt.get('value') else '') + '.'
    ]
    problems = '; '.join(attempt.get('problems') or ())
    if problems:
        lines.append('    *   Problems that the checks recorded: ' +
                     _cut(problems, _LONGEST_PROBLEMS))
    for key, label in (('said', 'ATTEMPT'), ('method', 'METHOD'),
                       ('obstacle', 'OBSTACLE'), ('searched', 'SEARCHED')):
        if attempt.get(key):
            lines.append(f'    *   `{label}`: {attempt[key]}')
    return lines


def _step_line(step: Mapping) -> str:
    arguments = step.get('arguments') or {}
    given = ' ' + ', '.join(
        f'{name}={value}'
        for name, value in sorted(arguments.items())) if arguments else ''
    return (f'{step.get("number") or "-"}.  Before round '
            f'{step.get("round") or "-"}: `{step.get("action")}`{given}, by '
            f'the {step.get("by")}. Why: {_cut(step.get("why") or "-", 400)} '
            f'Result: {_cut(str(step.get("result") or "-"), _LONGEST_RESULT)}')


def digest(view: View) -> str:
    """Returns the digest of a task (module docstring)."""
    challenge = view.challenge
    lines = [
        '## The task', '',
        f'Solvers work on the sealed challenge `{challenge.unit}`, '
        f'`{challenges.json_file(challenge.domain, challenge.question)}`: '
        f'a {challenge.kind}, with the direction(s) ' +
        ', '.join(f'`{side}`' for side in view.directions) + '. A round '
        'starts Solvers in parallel, each in one direction, on a branch of '
        'its own. Lean and the checkers decide on each attempt, and the best '
        'verified one of each direction is kept and delivered when the task '
        'ends.', '', '## What stands', ''
    ]
    lines += solve_briefs.standing_lines(
        view.best) or ['*   No solution of the challenge exists yet.']
    lines += solve_briefs.informal_lines(view.proofs)
    left = max(view.most_rounds - view.rounds, 0)
    lines += [
        '', '## What is left', '',
        f'*   Rounds: {view.rounds} run from this commit, {left} left of '
        f'{view.most_rounds}.', f'*   Solvers: {view.solvers} at once, at most.'
    ]
    if view.cap is None:
        lines.append('*   Tokens: this command used '
                     f'{budget.show(view.used)}, weighted. It has no cap.')
    else:
        lines.append(f'*   Tokens: {budget.show(view.used)} of a cap of '
                     f'{budget.show(view.cap)} used, weighted. Once it is '
                     'spent, nothing with a cost starts.')
    lines += ['', '## Attempts', '']
    if view.attempts:
        lines += [
            'As the scheduler recorded them. The closing lines are the '
            'Solvers\' own, and nobody checked them.', ''
        ]
        for attempt in view.attempts:
            lines += _attempt_lines(attempt)
    else:
        lines.append('No attempt has been made yet.')
    lines += ['', '## Notes in force', '']
    lines += [f'*   {note}' for note in view.notes
             ] or ['The Solvers get no notes of an Advisor.']
    if view.findings:
        lines += [
            '', '## What a literature search found', '',
            'Found by a search, and checked by nobody.', '', *view.findings
        ]
    lines += ['', '## Steps so far', '']
    lines += [_step_line(step) for step in view.steps
             ] or ['This is the first step of the task.']
    return '\n'.join(lines) + '\n'
