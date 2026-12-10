"""The tasks of the Solvers that the scheduler starts (``solve``).

A Solver's brief names the challenge and its direction, the best solution of
each direction, the earlier attempts in its direction and, in a round with a
plan, its route and the families of the other Solvers (``solve_planning``).
With notes of an Advisor in force, it has them (``solve_advice``), and
with findings of a literature search, those (``solve_literature``).

It also names the informal result that stands in its direction, if there
is one (``docs/review_modes.md``, "Informal results"): a proof in natural
language of a value that no solution reaches yet, which agents checked
and Lean did not. A solution at that value, or at a better one, is what
makes the informal result count as proved, so the Solver is asked to
follow its lemmas. The planner of a round reads the same lines, for every
direction.
"""

from collections.abc import Mapping, Sequence
import pathlib

from loopgt.core import challenges
from loopgt.core import paths
from loopgt.pipelines import solve_advice
from loopgt.pipelines import solve_planning
from loopgt.records import informal
from loopgt.records import informal_new
from loopgt.records import ledger
from loopgt.records import searched as searched_lib


def standing_lines(best: Mapping[str, dict]) -> list[str]:
    """One line for the best solution of each direction, as a brief has
    them (``brief``)."""
    lines = []
    for direction, found in sorted(best.items()):
        where = (f', on the branch `{found["branch"]}` (read it with '
                 f'`git show {found["branch"]}:<path>`)'
                 if found.get('branch') else '')
        lines.append(f'*   The best `{direction}` so far: '
                     f'{found.get("value") or "proved"}, by `{found["claim"]}`'
                     f'{where}.')
    return lines


def informal_proofs(root: pathlib.Path,
                    challenge: challenges.Challenge) -> dict[str, dict]:
    """Returns the informal result that stands in each direction of a
    challenge, in the work tree at root (``informal_new.standing``)."""
    return informal_new.standing(root,
                                 ledger.load_all(root)[0], challenge.domain,
                                 challenge.question)


def informal_lines(proofs: Mapping[str, dict]) -> list[str]:
    """One line for the informal result that stands in each direction, as
    a brief has it (module docstring)."""
    return [
        f'*   An informal proof of `{direction}`' +
        (f' {found["value"]}' if found.get('value') else '') +
        f' exists: `{paths.RESULTS_DIR}/{found["result"]}/'
        f'{informal.PROOF_NAME}`. Agents checked it and Lean did not, so one '
        'of its lemmas may be wrong. A solution at that value, or at a '
        'better one, proves it in Lean: follow its lemmas, and where one '
        'does not hold, say which in your closing lines.'
        for direction, found in sorted(proofs.items())
    ]


def _route_lines(route: solve_planning.Route,
                 others: Sequence[solve_planning.Route]) -> list[str]:
    """The part of a brief that gives a Solver its route."""
    lines = [
        '', 'Route for this run, from the planner of this round '
        f'(`{solve_planning.PROMPT}`):', '', f'*   Family: {route.family}.',
        f'*   Route: {route.route}'
    ]
    if route.avoid:
        lines.append(f'*   Avoid: {route.avoid}')
    lines += [
        '', "The route is another agent's advice, which nobody checked, not "
        'an order. If it fails early, take another and say so in your '
        'closing lines.'
    ]
    if others:
        lines.append('The other Solvers of this round take: ' + '; '.join(
            f'`{other.side}`, {other.family}' for other in others) +
                     '. Do not repeat their routes.')
    return lines


def _note_lines(noted: Sequence[str]) -> list[str]:
    """The part of a brief that gives a Solver the notes of the Advisor."""
    return [
        '', 'Notes on the process for the Solvers of this challenge, from an '
        'Advisor that read earlier attempts or from the operator '
        f'(`{solve_advice.PROMPT}`):', '', *(f'*   {note}' for note in noted),
        '', 'They are advice on how to work, not an order, and nobody checked '
        'them. A note is asked to say nothing about the mathematics: where '
        'one does, it carries no weight.'
    ]


def _finding_lines(found: Sequence[str]) -> list[str]:
    """The part of a brief that gives a Solver what a search found."""
    return [
        '', 'What a search of the literature found for this challenge '
        '(`agents/prompts/solve_literature.md`):', '', *found, '',
        'An agent found and read these sources, and nobody checked what it '
        'says of them: read a source yourself before you build on it. A '
        'theorem of a paper is no step of a proof in Lean; prove what you '
        'use.'
    ]


def brief(
    challenge: challenges.Challenge,
    side: str,
    best: Mapping[str, dict],
    earlier: Sequence[dict],
    route: solve_planning.Route | None = None,
    others: Sequence[solve_planning.Route] = (),
    proofs: Mapping[str, dict] | None = None,
    noted: Sequence[str] = (),
    found: Sequence[str] = ()
) -> str:
    """Returns a Solver's task (``solve``, "The brief").

    Args:
        challenge: The challenge.
        side: The direction to work in.
        best: The best solution of each direction, from the base or from a
            verified attempt: its ``claim`` and ``value``, and the
            ``branch`` that holds it if it is an attempt's.
        earlier: The attempts in this direction so far.
        route: The Solver's route, if the round has a plan.
        others: The routes of the other Solvers of the round.
        proofs: The informal result that stands in each direction
            (``informal_proofs``); the brief names the one of ``side``.
        noted: The notes of the Advisor in force for the challenge
            (``solve_advice.notes``).
        found: What a literature search found for the challenge, as lines
            (``solve_literature.finding_lines``).
    """
    lines = [
        f'Solve the challenge `{challenge.unit}` in the direction `{side}`, '
        'as `agents/roles/solver.md` and `agents/prompts/solver.md` say, '
        'in this work tree.', ''
    ]
    lines += standing_lines(best)
    if side not in best:
        lines.append(f'*   No solution of `{side}` exists yet: beat the '
                     'baseline of the challenge.')
    lines += informal_lines({
        key: found for key, found in (proofs or {}).items() if key == side
    })
    if earlier:
        lines += ['', 'Earlier attempts in this direction:', '']
        lines += [earlier_line(attempt) for attempt in earlier]
    if route is not None:
        lines += _route_lines(route, others)
    if noted:
        lines += _note_lines(noted)
    if found:
        lines += _finding_lines(found)
    lines += [
        '', 'In this run: one solution, in this direction, with no '
        'hypothesis (no `--assuming`). Commit it on the branch you are on; '
        'do not push and open no pull request: the scheduler that started '
        'you checks it and delivers it. End with the four lines of '
        '`agents/prompts/solver.md`, "When a pipeline started you".'
    ]
    return '\n'.join(lines) + '\n'


def earlier_line(attempt: Mapping[str, str | None],
                 with_side: bool = False) -> str:
    """The line of an earlier attempt in a brief: its outcome and what its
    closing lines said; for a planner, which reads every direction, its
    direction too."""
    where = f'`{attempt["side"]}`, run' if with_side else 'Run'
    parts = [
        f'*   {where} `{attempt.get("run_id") or "-"}`: {attempt["outcome"]}' +
        (f', {attempt["value"]}' if attempt.get('value') else '')
    ]
    for key, label in (('method', 'Method'), ('obstacle', 'Obstacle'),
                       ('searched', 'Searched without success')):
        said = attempt.get(key) or ''
        if said and not (key == 'searched' and searched_lib.is_nothing(said)):
            parts.append(f'{label}: {said}')
    return '. '.join(parts) + '.'
