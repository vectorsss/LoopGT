"""How far the solutions of a challenge moved its bounds.

A bound challenge has a published baseline on each side, which its Lean file
defines as ``lowerBaseline`` and ``upperBaseline``, and the verified
solutions that raised the lower bound or lowered the upper one
(``models.Challenge.history``). This module reads the values that it can:
an integer, a fraction or the square root of one. A value it cannot read,
such as a supremum, leaves its side unknown, and the site then says less.
A reduction, which holds only if a conjecture does, moves no bound.
"""

from collections.abc import Iterable
import dataclasses
import fractions
import math
import re

from loopgt.website import chain_wording
from loopgt.website import markdown
from loopgt.website import models
from loopgt.website import wording

LOWER = 'lower'
UPPER = 'upper'
# Where a question stands, for the list of questions: a solution settled
# its challenge, moved a bound, nothing happened yet, or it left the list
# (``loopgt.records.questions``). The pipeline that seals a solution which
# settles a question retires it, so a settled one stays listed only until
# then.
SETTLED = 'settled'
MOVED = 'moved'
UNSOLVED = 'unsolved'
RETIRED = 'retired'
STATES = (SETTLED, MOVED, UNSOLVED, RETIRED)
# The status of a question while it is listed, and the group of the three
# states before it leaves the list. The list shows a question's group, then
# its state, each a badge and a filter, the group first.
OPEN = 'open'
FILTERS = (OPEN, SETTLED, MOVED, UNSOLVED, RETIRED)

_INTEGER = re.compile(r'^\(?(-?\d+)\)?$')
_FRACTION = re.compile(r'^\(?(-?\d+) *\/ *(\d+)\)?$')
_ROOT = re.compile(r'^Real\.sqrt *\((\d+)(?: *\/ *(\d+))?\)$')


@dataclasses.dataclass(frozen=True)
class Value:
    """A value of a bound.

    Attributes:
        shown: How the site writes it, as in ``13/9`` or ``√(5/2)``.
        number: Its value, for the picture.
        exact: Its value as a fraction; None for a root, which only
            ``number`` holds.
    """
    shown: str
    number: float
    exact: fractions.Fraction | None = None

    @property
    def approximate(self) -> str:
        """Its value to three decimals, or '' if ``shown`` is exact and
        short enough."""
        if re.fullmatch(r'-?\d+(\.\d{1,3})?', self.shown):
            return ''
        return f'{self.number:.3f}'


def _fraction(numerator: int, denominator: int) -> Value:
    found = fractions.Fraction(numerator, denominator)
    if found.denominator == 1:
        return Value(str(found.numerator), float(found), found)
    digits = math.log10(found.denominator)
    if digits == int(digits):
        return Value(f'{float(found):.{int(digits)}f}', float(found), found)
    return Value(f'{found.numerator}/{found.denominator}', float(found), found)


def parse(expression: str) -> Value | None:
    """Returns a value written in Lean or in a solution's record, or None if
    it is not an integer, a fraction or the square root of one."""
    expression = expression.strip()
    found = _INTEGER.match(expression)
    if found:
        return _fraction(int(found.group(1)), 1)
    found = _FRACTION.match(expression)
    if found and int(found.group(2)):
        return _fraction(int(found.group(1)), int(found.group(2)))
    found = _ROOT.match(expression)
    if found:
        top, bottom = int(found.group(1)), int(found.group(2) or 1)
        inside = str(top) if bottom == 1 else f'{top}/{bottom}'
        return Value(f'√({inside})', math.sqrt(top / bottom))
    return None


@dataclasses.dataclass(frozen=True)
class Step:
    """A solution that moved a bound.

    Attributes:
        bound: The solution, as the challenge's history has it.
        before: The bound it improved: the baseline or an earlier
            solution's value; None if it is not known.
        after: Its own value; None if it cannot be read.
    """

    @property
    def counts(self) -> bool:
        """Whether it moved the bound: its value is known, and it is no
        reduction."""
        return self.after is not None and not self.bound.assuming

    bound: models.Bound
    before: Value | None
    after: Value | None


@dataclasses.dataclass(frozen=True)
class Progress:
    """The bounds of a challenge: published, and now.

    Attributes:
        published: The baseline of each side whose value is known.
        best: The best bound of each side whose value is known: the
            baseline, or the solution that improved on it most, a reduction
            aside.
        steps: The solutions of a side, oldest first.
        best_from: The result that gives each side's best bound, for a side
            that a solution improved.
        proofs: The solutions that settle a conjecture: ``proof`` or
            ``refutation``.
    """
    published: dict[str, Value]
    best: dict[str, Value]
    steps: tuple[Step, ...]
    proofs: tuple[models.Bound, ...]
    best_from: dict[str, str] = dataclasses.field(default_factory=dict)

    @property
    def moved(self) -> bool:
        """Whether a solution improved a bound."""
        return any(step.counts for step in self.steps)

    @property
    def meet(self) -> bool:
        """Whether the best bounds of both sides are equal: exactly where
        both are fractions."""
        lower, upper = self.best.get(LOWER), self.best.get(UPPER)
        if lower is None or upper is None:
            return False
        if lower.exact is not None and upper.exact is not None:
            return lower.exact == upper.exact
        return math.isclose(lower.number, upper.number)

    def gap(self, which: dict[str, Value]) -> float | None:
        """Returns the distance between the two sides, if both are known."""
        if LOWER in which and UPPER in which:
            return which[UPPER].number - which[LOWER].number
        return None


def _better(side: str, one: Value | None, other: Value | None) -> bool:
    """Whether ``one`` is a better bound of a side than ``other``."""
    if one is None:
        return False
    if other is None:
        return True
    if side == LOWER:
        return one.number > other.number
    return one.number < other.number


def progress(challenge: models.Challenge) -> Progress:
    """Returns how far the solutions of a challenge moved its bounds."""
    published = {}
    for side in (LOWER, UPPER):
        value = parse(challenge.baselines.get(side, ''))
        if value is not None:
            published[side] = value
    best = dict(published)
    best_from = {}
    steps = []
    proofs = []
    for bound in challenge.history:
        if not bound.result_id:
            continue
        if bound.side not in (LOWER, UPPER):
            proofs.append(bound)
            continue
        step = Step(bound, best.get(bound.side), parse(bound.value))
        steps.append(step)
        if step.counts and _better(bound.side, step.after, step.before):
            best[bound.side] = step.after
            best_from[bound.side] = bound.result_id
    return Progress(published, best, tuple(steps), tuple(proofs), best_from)


def state(question: models.Question) -> str:
    """Returns where a question stands (``STATES``). Whether it is settled
    is the core's rule (``models.Challenge.closing``), which retires it."""
    if question.status != OPEN:
        return RETIRED
    if question.challenge is None:
        return UNSOLVED
    if question.challenge.closing:
        return SETTLED
    return MOVED if progress(question.challenge).moved else UNSOLVED


def tags(question: models.Question) -> tuple[str, ...]:
    """Returns the filters that show a question (``FILTERS``): an open one
    has its group and its state, one that left the list only that."""
    found = state(question)
    return (found,) if found == RETIRED else (OPEN, found)


def settled_by(question: models.Question) -> list[str]:
    """Returns the results that settle a question's challenge: the
    solutions that gave the bounds where they meet, or that proved or
    refuted its conjecture (``models.Challenge.closing``)."""
    if question.challenge is None:
        return []
    return list(question.challenge.closing)


def _value(step: Step) -> str:
    """Returns the value that a solution gave its side, after the one that
    it improved, and the conjecture that it assumes if it is a reduction."""
    value = step.after.shown if step.after else step.bound.value
    if step.before is not None:
        value = f'{step.before.shown} → {value}'
    if step.bound.assuming:
        value += wording.BOUND_ASSUMING.format(assuming=step.bound.assuming)
    return value


def moves(challenge: models.Challenge) -> dict[str, str]:
    """Returns what each solution of a challenge did, in the words of a
    line under its question: ``Lower bound 13/9 → 158/107`` or ``Conjecture
    proved``. By the result's id: the bounds as the challenge's history has
    them, oldest first, then what settled a conjecture.
    """
    moved = progress(challenge)
    found = {
        step.bound.result_id:
            chain_wording.DID[step.bound.side].format(value=_value(step))
        for step in moved.steps
    }
    for bound in moved.proofs:
        found[bound.result_id] = chain_wording.DID.get(bound.side, bound.side)
    return found


def solution_titles(
    found: Iterable[tuple[models.Question,
                          models.Challenge]]) -> dict[str, str]:
    """Returns the title that the site gives each solution: its question,
    then what it moved, as in ``Q6 · Symmetric paving matroid games: lower
    bound 13/9 → 158/107``.

    Args:
        found: Each question that has a challenge, with its challenge.

    Returns:
        The title of each solution, by its result's id.
    """
    titles = {}
    for question, challenge in found:
        name = markdown.plain(question.title)
        if question.label:
            name = f'{question.label} · {name}'
        moved = progress(challenge)
        for step in moved.steps:
            titles[step.bound.result_id] = wording.SOLUTION_TITLE.format(
                question=name, side=step.bound.side, value=_value(step))
        for bound in moved.proofs:
            titles[bound.result_id] = wording.SOLUTION_SETTLES.format(
                question=name,
                how=wording.SOLUTION_HOW.get(bound.side, bound.side))
    return titles
