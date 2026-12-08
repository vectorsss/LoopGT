"""The tasks of the Solvers that the scheduler starts (``solve``).

A Solver's brief names the challenge and its direction, the best solution of
each direction, the earlier attempts in its direction and, in a round with a
plan, its route and the families of the other Solvers (``solve_planning``).
"""

from collections.abc import Mapping, Sequence

from loopgt.core import challenges
from loopgt.pipelines import solve_planning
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


def brief(
    challenge: challenges.Challenge,
    side: str,
    best: Mapping[str, dict],
    earlier: Sequence[dict],
    route: solve_planning.Route | None = None,
    others: Sequence[solve_planning.Route] = ()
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
    """
    lines = [
        f'Solve the challenge `{challenge.unit}` in the direction `{side}`, '
        'as `agents/roles/solver.md` says, in this work tree.', ''
    ]
    lines += standing_lines(best)
    if side not in best:
        lines.append(f'*   No solution of `{side}` exists yet: beat the '
                     'baseline of the challenge.')
    if earlier:
        lines += ['', 'Earlier attempts in this direction:', '']
        lines += [earlier_line(attempt) for attempt in earlier]
    if route is not None:
        lines += _route_lines(route, others)
    lines += [
        '', 'In this run: one solution, in this direction, with no '
        'hypothesis (no `--assuming`). Commit it on the branch you are on; '
        'do not push and open no pull request: the scheduler that started '
        'you checks it and delivers it. End with the four lines of '
        '`agents/roles/solver.md`, "When a pipeline started you".'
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
