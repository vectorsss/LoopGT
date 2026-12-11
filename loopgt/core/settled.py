"""Which open questions the sealed solutions of their challenges settle.

A question's challenge (``challenges``) is settled when

*   a conjecture: a sealed solution proves it or refutes it, and none does
    the other;
*   a bound: its best lower bound and its best upper bound meet. The best of
    a side is the best of its baseline and of the values of the sealed
    solutions of that side, the highest lower bound and the lowest upper
    bound. The lower side's predicate must allow the two to be equal:
    ``RaisesLowerBound`` says that the worst case exceeds its value, so that
    side never meets an upper bound, and a value equal to the upper bound
    is a contradiction, which ``solve.crossing`` reports.

A baseline counts only as its challenge's Lean file defines it, on one line,
``def <side>Baseline : ℝ := <value>``, with a value that is an integer or
the quotient of two: ``1``, ``27 / 19``. Any other value, such as
``Real.sqrt (5 / 2)``, is not read, and that side meets the other only
through a solution.

The solutions that close the gap are, for a bound, those whose value is
the best of its side, and for a conjecture, its proofs or its refutations.
The one that settles the question is, of those, for a bound the one sealed
last, and for a conjecture the one sealed first. A reduction counts on
neither side: it holds only under its hypothesis.

A challenge that is settled gets no Solver: the scheduler of the Solvers
asks ``meeting`` too, about the solutions in its tree and the attempts that
it verified (``loopgt.pipelines.solve``).

``seal_solutions`` retires each settled question that is still open in its
register (``loopgt.records.questions.retire``), as answered by the solution
that settles it, and the result review accepts a question answered by a
solution only if that solution closes its gap (``ci/gate/retirements.py``).
"""

from collections.abc import Collection, Iterable, Mapping
import dataclasses
import fractions
import pathlib
import re

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions

# The lower predicate whose value the worst case exceeds strictly.
_STRICT_LOWER = 'RaisesLowerBound'
_BASELINE = re.compile(
    r'^def +(lower|upper)Baseline *: *\S+ *:= *(-?\d+)(?: */ *(\d+))? *$',
    re.MULTILINE)


@dataclasses.dataclass(frozen=True)
class Settled:
    """A question that a sealed solution settles.

    Attributes:
        domain: The domain.
        question: The question's id.
        claim: The solution that settles it, its claim's name.
        closing: The solutions that close its gap, ``claim`` among them, in
            the order of their seals.
    """
    domain: str
    question: str
    claim: str
    closing: tuple[str, ...] = ()


def baselines(text: str) -> dict[str, fractions.Fraction]:
    """Returns the baselines of a challenge that its Lean file defines as
    rational numbers (module docstring), by side.

    Args:
        text: The text of the challenge's Lean file.
    """
    found = {}
    for side, numerator, denominator in _BASELINE.findall(text):
        if denominator and int(denominator) == 0:
            continue
        found[side] = fractions.Fraction(int(numerator), int(denominator or 1))
    return found


def _sealed_solutions(
        root: pathlib.Path,
        challenge: challenges.Challenge) -> list[solutions.Solution]:
    """Returns the sealed solutions of a challenge, but reductions."""
    found = []
    pack = root / paths.DOMAINS_DIR / challenge.domain
    for claim in domains.claim_ids(pack):
        try:
            solution = solutions.load(root, challenge.domain, claim)
        except solutions.SolutionError:
            continue
        if (solution is not None and solution.question == challenge.question and
                not solution.assuming and
                seal.level(root, solution.unit) != seal.DRAFT):
            found.append(solution)
    return found


def meeting(
    challenge: challenges.Challenge, lean_text: str,
    values: Mapping[str, Iterable[fractions.Fraction]]
) -> fractions.Fraction | None:
    """Returns the value at which the two sides of a bound meet (module
    docstring), or None.

    Args:
        challenge: The challenge; a conjecture has no sides that meet.
        lean_text: The text of its Lean file, for the baselines.
        values: The values that solutions prove, by side.
    """
    lower = challenge.sides.get(challenges.LOWER)
    if lower is None or challenges.UPPER not in challenge.sides or (
            lower.predicate == _STRICT_LOWER):
        return None
    known = baselines(lean_text)
    best = {}
    for side, pick in ((challenges.LOWER, max), (challenges.UPPER, min)):
        found = list(values.get(side, ()))
        if side in known:
            found.append(known[side])
        if not found:
            return None
        best[side] = pick(found)
    low, high = best[challenges.LOWER], best[challenges.UPPER]
    return low if low == high else None


def _closing(challenge: challenges.Challenge, lean_text: str,
             found: list[solutions.Solution],
             sealed_at: dict[str, str]) -> list[str]:
    """Returns the solutions that close a challenge's gap (module docstring),
    in the order of their seals; none if it is not settled."""

    def when(solution: solutions.Solution) -> tuple[str, str]:
        return (sealed_at.get(solution.unit, ''), solution.claim)

    if challenge.kind == challenges.CONJECTURE:
        if len({solution.side for solution in found}) != 1:
            return []
        return [solution.claim for solution in sorted(found, key=when)]
    point = meeting(
        challenge, lean_text, {
            side: [
                s.value for s in found if s.side == side and s.value is not None
            ] for side in challenges.SIDES
        })
    if point is None:
        return []
    return [s.claim for s in sorted(found, key=when) if s.value == point]


def settled(root: pathlib.Path,
            domain: str,
            only: Collection[str] | None = None) -> list[Settled]:
    """Returns the questions of a domain that sealed solutions settle.

    Args:
        root: Repository root.
        domain: The domain.
        only: The questions to consider, or None for every one with a sealed
            or frozen challenge.

    Returns:
        Each settled question with the solution that settles it, in the
        order of the challenges' ids.
    """
    try:
        pack = domains.load(root, domain)
    except domains.DomainError:
        return []
    sealed_at = {
        name: str(entry.get('sealed_at') or '')
        for name, entry in freeze.read_seals(root).items()
    }
    found = []
    for question in challenges.ids(root / paths.DOMAINS_DIR / domain):
        if only is not None and question not in only:
            continue
        if seal.level(root, f'{domain}@{question}') == seal.DRAFT:
            continue
        try:
            challenge = challenges.load(root, domain, question)
            lean_text = (root / challenges.lean_file(pack, question)).read_text(
                encoding='utf-8')
        except (challenges.ChallengeError, OSError):
            continue
        closing = _closing(challenge, lean_text,
                           _sealed_solutions(root, challenge), sealed_at)
        if closing:
            first = challenge.kind == challenges.CONJECTURE
            claim = closing[0] if first else closing[-1]
            found.append(Settled(domain, question, claim, tuple(closing)))
    return found
