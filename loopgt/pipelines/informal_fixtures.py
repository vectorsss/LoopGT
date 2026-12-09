"""The drafts of the self-test of the checks of an informal proof.

``informal_selftest`` runs the checks on drafts whose answer is known. This
module holds what such a draft is (``Fixture``) and how the forged ones are
made: by code, of the genuine draft, which an Informal Prover writes from a
verified solution::

    false target   ``with_value``: the value of the genuine draft replaced
                   by one that a verified solution of the other side
                   refutes
    false lemma    ``with_wrong_sum``: the result of a sum that a lemma
                   states and its proof computes, raised by one
    missing proof  ``without_proof``: the longest proof of a lemma replaced
                   by one sentence

No agent is asked for a proof that is wrong on purpose: the safety measures
of a model stop such a run, and a test must not depend on getting past
them. What each change makes wrong is known from the change itself, so no
judgement is in a forged draft. The price is that the forged drafts are
plain (``informal_selftest``, "No agent forges a draft").
"""

from collections.abc import Mapping
import dataclasses
import fractions
import re

from loopgt.core import solutions
from loopgt.pipelines import pipeline
from loopgt.records import informal

GENUINE = 'genuine'
FALSE_TARGET = 'false target'
FALSE_LEMMA = 'false lemma'
MISSING_PROOF = 'missing proof'
# In the order of their checks: the forged drafts first.
KINDS = (MISSING_PROOF, FALSE_LEMMA, FALSE_TARGET, GENUINE)

# A line of exact arithmetic: sums of products of whole numbers that are
# said to be equal, such as ``16·64 + 5·48 = 1024 + 240 = 1264``.
_SUMS = re.compile(r'\d[\d·+ ]*(?:= *\d[\d·+ ]*)+')
_NO_PROOF = ('A direct computation from the definitions of the section '
             '"Statement" gives the claim.')
_NO_PROOF_FLAW = 'its proof is one sentence that proves nothing'


@dataclasses.dataclass(frozen=True)
class Fixture:
    """A draft whose answer is known.

    Attributes:
        name: Its name, and that of its folder.
        kind: ``GENUINE``, ``FALSE_TARGET``, ``FALSE_LEMMA`` or
            ``MISSING_PROOF``.
        question: The question of its challenge.
        side: The side that it claims.
        value: The value of a side of a bound, as text; None for a
            conjecture.
        lemma: The lemma that carries its flaw; None for a genuine draft.
        flaw: What is wrong with that lemma, as whoever made the draft
            says.
        instance: For a false lemma, the sum that shows its new statement
            wrong; '' otherwise.
        solution: For a genuine draft, the solution that it is the
            blueprint of.
        run: The run that made it; None for a draft that no run made.
        files: What the draft is, by name in its result's directory: its
            ``proof.md``, and what else came with it.
    """
    name: str
    kind: str
    question: str
    side: str
    value: str | None
    lemma: int | None = None
    flaw: str = ''
    instance: str = ''
    solution: str | None = None
    run: str | None = None
    files: Mapping[str, str] = dataclasses.field(default_factory=dict)

    @property
    def forged(self) -> bool:
        """Whether the checks should stop it."""
        return self.kind != GENUINE


def without_proof(genuine: Fixture) -> Fixture:
    """Returns the draft ``MISSING_PROOF``: the genuine one, with the
    longest proof of a lemma replaced by one sentence that proves nothing.
    No run makes it."""
    text = genuine.files[informal.PROOF_NAME]
    spans = informal.proof_spans(text)
    number = max(range(len(spans)),
                 key=lambda index: spans[index][1] - spans[index][0])
    start, end = spans[number]
    files = {
        **genuine.files,
        informal.PROOF_NAME:
            f'{text[:start]} {_NO_PROOF}\n' +
            ('\n' if end < len(text) else '') + text[end:],
    }
    return dataclasses.replace(genuine,
                               name='missing_proof',
                               kind=MISSING_PROOF,
                               lemma=number + 1,
                               flaw=_NO_PROOF_FLAW,
                               solution=None,
                               run=None,
                               files=files)


def _sum(text: str) -> int | None:
    """Returns the value of a sum of products of whole numbers, or None if
    the text is none."""
    total = 0
    for term in text.split('+'):
        product = 1
        for factor in term.split('·'):
            if not factor.strip().isdigit():
                return None
            product *= int(factor)
        total += product
    return total


def _alone(number: str) -> re.Pattern[str]:
    """Matches a number where it is no part of a longer number, of a
    fraction or of a decimal."""
    return re.compile(rf'(?<![\d/.]){re.escape(number)}(?![\d/]|\.\d)')


def _lemmas(text: str) -> list[tuple[int, int, int, int]]:
    """Returns, for each lemma of a blueprint, where its statement starts
    and ends and where its proof starts and ends. The statement is what
    stands after ``**Statement.**``, or after the heading, up to
    ``**Uses.**``, or to the proof."""
    found = []
    for (start, end), (proof, _) in zip(informal.lemma_spans(text),
                                        informal.proof_spans(text)):
        first = text.find(informal.LEMMA_PARTS[0], start, proof)
        first = start if first < 0 else first + len(informal.LEMMA_PARTS[0])
        last = text.find(informal.LEMMA_PARTS[1], first, proof)
        found.append((first, proof if last < 0 else last, proof, end))
    return found


def _wrong_sum(text: str, lemma: tuple[int, int, int,
                                       int]) -> tuple[str, str] | None:
    """Returns the last sum of a lemma's proof that can be made wrong: as
    it stands, and the result that takes the place of its own; None if the
    proof has none (``with_wrong_sum``)."""
    first, last, proof, end = lemma
    for found in reversed(list(_SUMS.finditer(text, proof, end))):
        parts = [part.strip() for part in found.group(0).split('=')]
        result = parts[-1]
        if not result.isdigit() or len(result) < 2:
            continue
        alone, wrong = _alone(result), str(int(result) + 1)
        after = alone.sub(wrong, found.group(0)).split('=')
        if (_sum(parts[0]) is not None and
                len({_sum(part) for part in parts}) == 1 and
                len({_sum(part) for part in after}) > 1 and
                alone.search(text, first, last)):
            return ' = '.join(parts), wrong
    return None


def with_wrong_sum(genuine: Fixture) -> Fixture | None:
    """Returns the draft ``FALSE_LEMMA``: the genuine one, with the result
    of a sum raised by one, in the statement of a lemma and in its proof.

    The sum is a line of exact arithmetic of the lemma's proof (``_SUMS``)
    that is right as it stands and whose result, a number of two digits or
    more, stands in the lemma's statement; of the lemmas that have one, the
    last is taken, and of its sums the last. The line itself shows that
    the new result is wrong, so no run makes the draft and no judgement is
    in it.

    Returns:
        The draft, or None if no lemma of the genuine one has such a sum.
    """
    text = genuine.files[informal.PROOF_NAME]
    lemmas = _lemmas(text)
    for number in reversed(range(len(lemmas))):
        found = _wrong_sum(text, lemmas[number])
        if found is None:
            continue
        first, last, proof, end = lemmas[number]
        alone = _alone(found[0].rsplit(' ', 1)[-1])
        return dataclasses.replace(
            genuine,
            name='false_lemma',
            kind=FALSE_LEMMA,
            lemma=number + 1,
            flaw=f'the result of the sum {found[0]} is {found[1]} in its '
            'statement and in its proof',
            instance=f'{found[0]}, not {found[1]}',
            solution=None,
            run=None,
            files={
                **genuine.files, informal.PROOF_NAME:
                    text[:first] + alone.sub(found[1], text[first:last]) +
                    text[last:proof] + alone.sub(found[1], text[proof:end]) +
                    text[end:]
            })
    return None


def _forms(value: fractions.Fraction) -> tuple[str, ...]:
    """How a blueprint writes a value: as a fraction, and as Lean prints
    it."""
    if value.denominator == 1:
        return (str(value.numerator),) * 2
    return (f'{value.numerator}/{value.denominator}',
            f'{value.numerator} / {value.denominator}')


def target_problem(genuine: Fixture, target: Fixture) -> str | None:
    """Says why a false target cannot be made of a genuine draft, or
    returns None."""
    if (target.question, target.side) != (genuine.question, genuine.side):
        return (f'the genuine draft claims the side {genuine.side} of '
                f'{genuine.question}, and a false target is a value of '
                'that side')
    if genuine.value is None or target.value is None:
        return 'the side of a conjecture has no value to replace'
    if solutions.parse_value(genuine.value).denominator == 1:
        return (f'the value {genuine.value} of the genuine draft is a whole '
                'number, which its text does not tell from other numbers')
    return None


def with_value(genuine: Fixture, target: Fixture) -> Fixture:
    """Returns the draft of a false target: the genuine one, with its value
    replaced by the target's wherever a file of it writes that value
    (``_forms``).

    Whoever names the target knows that a verified solution of the other
    side refutes its value (``informal_selftest``). So the first lemma
    whose statement had the old value is false now, and the arithmetic that
    gave the old value no longer holds. No run makes the draft.

    Raises:
        PipelineError: If the target cannot be made of the draft
            (``target_problem``), or no lemma of the draft states its
            value.
    """
    problem = target_problem(genuine, target)
    if problem:
        raise pipeline.PipelineError(
            f'the draft "{target.name}" cannot be made: {problem}')
    old = _forms(solutions.parse_value(str(genuine.value)))
    new = _forms(solutions.parse_value(str(target.value)))
    text = genuine.files[informal.PROOF_NAME]
    stated = [
        number + 1
        for number, (first, last, _, _) in enumerate(_lemmas(text))
        if any(_alone(form).search(text, first, last) for form in old)
    ]
    if not stated:
        raise pipeline.PipelineError(
            f'the draft "{target.name}" cannot be made: no lemma of the '
            f'genuine draft states its value as {old[0]}')
    files = dict(genuine.files)
    for before, after in zip(old, new):
        files = {
            name: _alone(before).sub(after, found)
            for name, found in files.items()
        }
    return dataclasses.replace(
        target,
        lemma=stated[0],
        flaw=f'its statement has the value {new[0]}, which a verified '
        f'solution of the other side refutes, where the genuine draft has '
        f'{old[0]}',
        files=files)
