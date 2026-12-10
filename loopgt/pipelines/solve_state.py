"""The record of the rounds on a challenge, and what its values mean.

The scheduler (``solve``) keeps what happened on a challenge in
``runs/solve/<domain>@<question>.json`` (``state_path``), which is not
committed: the attempts, the plans, the advice, the searches and the steps.
This module reads and writes that file, deals the directions of a round,
and compares the values of the attempts: which is the best of a side,
whether one beats another, and whether two sides cross. It starts no run.
"""

from collections.abc import Mapping, Sequence
import fractions
import json
import pathlib
import re

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import solutions
from loopgt.pipelines import solve_advice
from loopgt.pipelines import solve_planning

STATE_DIR = 'solve'
# What an attempt came to: its solution holds, it does not, or the run did
# not complete.
VERIFIED = 'verified'
NOT_VERIFIED = 'not verified'
# The lines that end a Solver's run (agents/prompts/solver.md).
CLOSING_KEYS = ('ATTEMPT', 'METHOD', 'OBSTACLE', 'SEARCHED')
_CLOSING = re.compile(
    r'^\s*\**(ATTEMPT|METHOD|OBSTACLE|SEARCHED)\**:\**[ \t]*(.*)$', re.M)
_STRICT_LOWER = 'RaisesLowerBound'
_LONGEST_LINE = 400


def directions(challenge: challenges.Challenge) -> tuple[str, ...]:
    """Returns the directions of a challenge (``solve``, "Directions")."""
    if challenge.kind == challenges.CONJECTURE:
        return (solutions.PROOF, solutions.REFUTATION)
    return tuple(side for side in challenges.SIDES if side in challenge.sides)


def runs_a_round(challenge: challenges.Challenge, solvers: int) -> int:
    """Returns how many Solvers a round starts on a challenge (``solve``,
    "Rounds")."""
    return max(solvers, len(directions(challenge)))


def state_path(root: pathlib.Path, challenge: str) -> pathlib.Path:
    """Returns where the attempts on a challenge are recorded."""
    return root / paths.RUNS_DIR / STATE_DIR / f'{challenge}.json'


def dealt(challenge: challenges.Challenge, solvers: int) -> list[str]:
    """The direction of each Solver of a round, as the scheduler deals them
    (module docstring, "Rounds")."""
    open_sides = list(directions(challenge))
    return [
        open_sides[i % len(open_sides)]
        for i in range(runs_a_round(challenge, solvers))
    ]


def rounds_planned(root: pathlib.Path, challenge: challenges.Challenge,
                   base: str, solvers: int, rounds: int) -> int:
    """How many of the rounds that a challenge still has from a commit
    start with a planner (module docstring, "Planning"): every one but, at
    most, the first, which has one only if it is worth a plan.

    Args:
        root: Repository root.
        challenge: The challenge.
        base: The commit.
        solvers: How many Solvers run at once.
        rounds: How many rounds the challenge gets from the commit, counting
            those run before.
    """
    state = load(root, challenge.unit, base)
    left = max(rounds - int(state.get('rounds') or 0), 0)
    first = solve_planning.wanted(dealt(challenge, solvers), state['attempts'])
    return left if first else max(left - 1, 0)


def rounds_advised(root: pathlib.Path, challenge: challenges.Challenge,
                   base: str, rounds: int) -> int:
    """How many of the rounds that a challenge still has from a commit may
    start with an Advisor (module docstring, "Advice"): every one but the
    first, which has one only if an attempt that ran and did not hold
    waits for one. A later round has none if every attempt before it held,
    so this is the most.

    Args:
        root: Repository root.
        challenge: The challenge.
        base: The commit.
        rounds: How many rounds the challenge gets from the commit, counting
            those run before.
    """
    state = load(root, challenge.unit, base)
    left = max(rounds - int(state.get('rounds') or 0), 0)
    first = solve_advice.wanted(state['attempts'],
                                int(state.get('advised') or 0))
    return left if first else max(left - 1, 0)


def rounds_run(root: pathlib.Path, challenge: str, base: str) -> int:
    """Returns how many rounds a challenge has had from a base commit."""
    return int(load(root, challenge, base).get('rounds') or 0)


def load(root: pathlib.Path, challenge: str, base: str) -> dict:
    """Reads the attempts on a challenge. From another base, the rounds
    start again, and the earlier attempts stay for the briefs."""
    path = state_path(root, challenge)
    try:
        found = json.loads(path.read_text(encoding='utf-8'))
    except (OSError, ValueError):
        found = None
    if not isinstance(found, dict) or not isinstance(found.get('attempts'),
                                                     list):
        found = {'challenge': challenge, 'attempts': []}
    if found.get('base') != base:
        found.update(base=base, rounds=0)
    return found


def save(root: pathlib.Path, state: dict) -> None:
    """Writes the record of a challenge."""
    path = state_path(root, state['challenge'])
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(state, indent=2) + '\n', encoding='utf-8')


def standing(root: pathlib.Path, domain: str,
             question: str) -> dict[str, list[dict]]:
    """Returns the solutions of a challenge in the work tree at root, by
    direction: each one's ``claim`` and ``value``, the value as text. A
    reduction and a rejected solution do not count, as in the gate's race."""
    found: dict[str, list[dict]] = {}
    pack = root / paths.DOMAINS_DIR / domain
    for claim in domains.claim_ids(pack):
        try:
            solution = solutions.load(root, domain, claim)
        except solutions.SolutionError:
            continue
        if (solution is None or solution.question != question or
                solution.assuming or _status(root, claim) == 'rejected'):
            continue
        found.setdefault(solution.side, []).append({
            'claim': claim,
            'value': None if solution.value is None else str(solution.value)
        })
    return found


def _status(root: pathlib.Path, claim: str) -> str | None:
    path = root / paths.RESULTS_DIR / claim / 'result.json'
    try:
        found = json.loads(path.read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return None
    return found.get('status') if isinstance(found, dict) else None


def best_value(side: str, values: Sequence[str | None]) -> str | None:
    """Returns the best of the values of one side: the highest lower bound,
    the lowest upper bound; for a conjecture, any."""
    known = [fractions.Fraction(value) for value in values if value is not None]
    if side == challenges.LOWER and known:
        return str(max(known))
    if side == challenges.UPPER and known:
        return str(min(known))
    return values[0] if values else None


def beats(side: str, value: str | None, others: Sequence[str | None]) -> bool:
    """Whether a value beats every other of its side strictly; a proof or a
    refutation beats nothing that settles the conjecture already."""
    if not others:
        return True
    if side in (solutions.PROOF, solutions.REFUTATION) or value is None:
        return False
    best = fractions.Fraction(best_value(side, others))
    new = fractions.Fraction(value)
    return new > best if side == challenges.LOWER else new < best


def crossing(challenge: challenges.Challenge, best: Mapping[str, dict]) -> str:
    """Says why the best of two directions cannot both hold, or ''."""
    if challenge.kind == challenges.CONJECTURE:
        if solutions.PROOF in best and solutions.REFUTATION in best:
            return (f'{challenge.unit}: the conjecture is both proved and '
                    'refuted, so the Setup or the challenge is inconsistent. A '
                    'person reads it before anything of it is merged')
        return ''
    lower, upper = (
        best.get(side, {}).get('value') for side in challenges.SIDES)
    if lower is None or upper is None:
        return ''
    low, high = fractions.Fraction(lower), fractions.Fraction(upper)
    strict = challenge.sides[challenges.LOWER].predicate == _STRICT_LOWER
    if low > high or (low == high and strict):
        return (
            f'{challenge.unit}: the lower bound {lower} and the upper bound '
            f'{upper} are both proved, and they cannot both hold: the '
            'challenge cannot mean what its question asks. A person '
            'reads it before anything of it is merged')
    return ''


def closing_lines(text: str) -> dict[str, str]:
    """Returns the last ``ATTEMPT``, ``METHOD``, ``OBSTACLE`` and
    ``SEARCHED`` lines of a run's output, each cut to a few hundred
    characters."""
    found = {}
    for key, value in _CLOSING.findall(text):
        found[key] = value.strip()[:_LONGEST_LINE]
    return found
