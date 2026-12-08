"""Planning a round of Solvers: one run that gives each Solver a route.

Before a round, the scheduler (``solve``) may start one planner, a
Researcher that reads the challenge and the attempts so far and writes a
route for each Solver of the round: a method family and its first concrete
step (``agents/prompts/solve_planning.md``). The routes of one direction
differ in their family, so that the Solvers of a round do not repeat one
another, and a route says what earlier attempts showed to fail.

When
====

A plan helps only where there is something to tell apart or to learn from.
A round is planned if a direction gets two Solvers or more, or if the
challenge has attempts on record (``wanted``). The first round of one
Solver for each direction is never planned.

The plan
========

The planner writes ``plan.json`` (``NAME``) in its run's directory and
nothing else::

    {"routes": [{"direction": "upper", "family": "LP duality",
                 "route": "...", "avoid": null}]}

It has one route for each Solver of the round. The planner may split the
Solvers between the directions otherwise than the scheduler would, as long
as each direction keeps one. The scheduler checks the form of the plan
(``parse``) and nothing of its content: a route is advice to a Solver,
not an order, and what holds is decided on each attempt, by Lean
(``solve``, "Checking").

The planner names method families, which is a mathematical opinion. That is
on purpose: one run that writes every route of a round makes them differ by
construction, where independent briefings would differ by chance. A bad
plan costs runs and proves nothing wrong.

The run works in a fresh work tree of the base, which goes when it ends, so
it changes nothing that the Solvers start from. A planner that fails, or
whose plan does not pass the check, is logged, and the round runs with
plain briefs.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import json
import pathlib

from loopgt.core import challenges
from loopgt.core import paths
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions

PROMPT = 'agents/prompts/solve_planning.md'
# What the planner writes in its run's directory.
NAME = 'plan.json'
# The Researcher plays the planner: it picks what to work on and proves
# nothing itself.
PLANNER_ROLE = 'researcher'
# The longest family and the longest route or warning that a plan may hold,
# in characters: they go into every Solver's task.
_LONGEST_FAMILY = 80
_LONGEST_TEXT = 2000


@dataclasses.dataclass(frozen=True)
class Route:
    """The route of one Solver.

    Attributes:
        side: The direction to work in.
        family: The method family, a short label.
        route: The method and its first concrete step.
        avoid: What earlier attempts showed to fail, or ''.
    """
    side: str
    family: str
    route: str
    avoid: str = ''


def wanted(sides: Sequence[str], attempts: Sequence[Mapping]) -> bool:
    """Whether a round is worth a plan (module docstring, "When").

    Args:
        sides: The direction of each Solver of the round.
        attempts: The attempts on the challenge so far.
    """
    return len(set(sides)) < len(sides) or bool(attempts)


def task(challenge: challenges.Challenge, sides: Sequence[str],
         standing: Sequence[str], earlier: Sequence[str]) -> str:
    """Returns the planner's task.

    Args:
        challenge: The challenge.
        sides: The direction of each Solver of the round, as the scheduler
            would deal them.
        standing: One line for the best solution of each direction, as a
            Solver's brief has them.
        earlier: One line for each earlier attempt, likewise.
    """
    split = ', '.join(
        f'{sides.count(side)} on `{side}`' for side in dict.fromkeys(sides))
    lines = [
        f'Plan the next round of Solvers on the challenge `{challenge.unit}`.',
        '', f'This run plans a round: follow `{PROMPT}`, not '
        '`agents/prompts/research_loop.md`. Develop no claim, prove nothing '
        'and change no file of this work tree.', '',
        f'The round has {len(sides)} Solver(s). The scheduler would put '
        f'{split}; you may split them otherwise, as long as each direction '
        'keeps one.', ''
    ]
    lines += standing or ['*   No solution of the challenge exists yet.']
    if earlier:
        lines += ['', 'Earlier attempts:', '', *earlier]
    else:
        lines += ['', 'No attempt has been made yet.']
    lines += [
        '', f'Write the plan to {NAME} in your run directory '
        '(`LOOPGT_RUN_DIR`), with one route for each Solver of the round.'
    ]
    return '\n'.join(lines) + '\n'


def _text(value: object, longest: int) -> str | None:
    """A non-empty text of at most ``longest`` characters, or None."""
    if not isinstance(value, str) or not value.strip():
        return None
    return value.strip() if len(value.strip()) <= longest else None


def parse(plan: object, directions: Sequence[str],
          count: int) -> tuple[list[Route], list[str]]:
    """Reads a plan and checks its form (module docstring, "The plan").

    Args:
        plan: What ``plan.json`` holds.
        directions: The directions of the challenge.
        count: How many Solvers the round has.

    Returns:
        The routes, in the plan's order, and one message per violation: a
        plan that is no object with a list ``routes``, a number of routes
        that is not ``count``, a route without its direction, family or
        route or with a text that is too long, a direction that has no
        route, or two routes of one direction with the same family. With a
        violation the routes do not count.
    """
    raw = plan.get('routes') if isinstance(plan, dict) else None
    if not isinstance(raw, list):
        return [], ['the plan is not an object with a list "routes"']
    found: list[str] = []
    if len(raw) != count:
        found.append(f'the plan has {len(raw)} route(s) for {count} Solver(s)')
    routes = []
    for number, entry in enumerate(raw, 1):
        entry = entry if isinstance(entry, dict) else {}
        side = entry.get('direction')
        family = _text(entry.get('family'), _LONGEST_FAMILY)
        route = _text(entry.get('route'), _LONGEST_TEXT)
        avoid = entry.get('avoid')
        if side not in directions:
            found.append(f'route {number} names no direction of the '
                         f'challenge ({", ".join(directions)})')
        elif family is None or route is None:
            found.append(
                f'route {number} lacks a "family" of at most '
                f'{_LONGEST_FAMILY} characters or a "route" of at most '
                f'{_LONGEST_TEXT}')
        elif avoid is not None and (not isinstance(avoid, str) or
                                    len(avoid.strip()) > _LONGEST_TEXT):
            found.append(f'route {number} has an "avoid" that is neither '
                         f'null nor a text of at most {_LONGEST_TEXT} '
                         'characters')
        else:
            routes.append(Route(side, family, route, (avoid or '').strip()))
    for side in directions:
        families = [
            ' '.join(route.family.lower().split())
            for route in routes
            if route.side == side
        ]
        if not families:
            found.append(f'the direction "{side}" has no route')
        elif len(set(families)) < len(families):
            found.append(f'two routes of "{side}" have the same family')
    return ([], found) if found else (routes, [])


def make(context: pipeline.Context, repository: delivery.Repository,
         challenge: challenges.Challenge, base: str, text: str,
         directions: Sequence[str],
         count: int) -> tuple[str | None, list[Route]]:
    """Runs the planner of a round and reads its plan.

    Args:
        context: The pipeline's context.
        repository: The repository.
        challenge: The challenge.
        base: The commit that the Solvers of the round start from.
        text: The planner's task (``task``).
        directions: The directions of the challenge.
        count: How many Solvers the round has.

    Returns:
        The planner's run, None if it did not start, and the routes, none if
        the run failed or its plan does not pass the check.
    """
    root = context.root
    try:
        with seal_solutions.fresh_tree(root, repository, base) as tree:
            record = pipeline.run_role(dataclasses.replace(context, root=tree),
                                       PLANNER_ROLE, text)
            pipeline.keep_run(tree, root, record.run_id)
    except (pipeline.PipelineError, delivery.DeliveryError, OSError) as error:
        context.log(f'{challenge.unit}: no plan for this round, since the '
                    f'planner did not run: {error}')
        return None, []
    if not record.ok:
        context.log(f'{challenge.unit}: no plan for this round, since the '
                    f'planner\'s run {record.run_id} ended with status '
                    f'"{record.status}"')
        return record.run_id, []
    routes, found = parse(read(root, record.run_id), directions, count)
    if found:
        context.log(f'{challenge.unit}: the plan of run {record.run_id} is '
                    'not used: ' + '; '.join(found))
    return record.run_id, routes


def read(root: pathlib.Path, run_id: str) -> object:
    """Returns the plan that a planner's run wrote, or None."""
    try:
        return json.loads(
            (root / paths.RUNS_DIR / run_id / NAME).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return None
