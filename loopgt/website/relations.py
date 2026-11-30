"""How a result relates to a paper, in fixed words.

Agents wrote the source records, so the site adds no judgement of its own: a
use in a record becomes one of the labels in ``wording`` by its role and its
optional fields, and nothing else.
"""

from collections.abc import Iterable
import dataclasses

from loopgt.records import sources
from loopgt.website import papers
from loopgt.website import wording

# The optional fields of a use (docs/source_records.md).
IMPROVED_TO = 'improved_to'
ANSWERED = 'answered'
ANSWERED_FULL = 'full'

MODEL = 'model'
_QUESTION = 'poses_question'
_LABELS = {
    MODEL: wording.MODEL_CITED,
    'construction': wording.CONSTRUCTION,
    'contains_result': wording.CONTAINS,
}
_BOUNDS = (sources.LOWER_BOUND, sources.UPPER_BOUND)
# The relations by which a result reaches another paper.
REACHING = (wording.BOUND_ADVANCED, wording.QUESTION_ANSWERED,
            wording.QUESTION_ANSWERED_PART, wording.CONTAINS)


@dataclasses.dataclass(frozen=True)
class Relation:
    """What a paper is to a result, at one place.

    Attributes:
        label: One of ``wording.RELATIONS``.
        paper: The paper.
        result_id: The result.
        place: The place in the paper, or None.
        value: The value there, with the bound proved instead, or ''.
        position: Where the record stands in the sources of the result.
    """
    label: str
    paper: papers.Paper
    result_id: str
    place: str | None
    value: str
    position: int = dataclasses.field(default=0, compare=False)


def label(use: dict) -> str | None:
    """Returns the label of a use of a source record.

    Args:
        use: The use.

    Returns:
        One of ``wording.RELATIONS``; None for a role this site does not know.
    """
    role = use.get('role')
    if role in _BOUNDS:
        return (wording.BOUND_ADVANCED
                if use.get(IMPROVED_TO) else wording.BOUND_CITED)
    if role == _QUESTION:
        if not use.get(ANSWERED):
            return wording.QUESTION_CITED
        return (wording.QUESTION_ANSWERED if use[ANSWERED] == ANSWERED_FULL else
                wording.QUESTION_ANSWERED_PART)
    return _LABELS.get(role)


def value(use: dict) -> str:
    """Returns the value of a use, with the bound proved instead, or ''."""
    if use.get('role') in _BOUNDS:
        return wording.bound(use['role'], use.get('value'),
                             use.get(IMPROVED_TO))
    return use.get('value') or ''


def describe(record: dict) -> str:
    """Returns what a source is to a result, in one line.

    Args:
        record: The source record.
    """
    parts = []
    for use in record.get('uses') or ():
        name = label(use)
        if name is not None:
            found = ', '.join(filter(None, (value(use), use.get('place'))))
            parts.append(f'{name}: {found}' if found else name)
    return '; '.join(parts)


def of_papers(table: Iterable[papers.Paper]) -> list[Relation]:
    """Returns the relations of all papers to results.

    Args:
        table: The papers.

    Returns:
        The relations by paper, label, result and place, in the order of
        ``wording.RELATIONS`` and of the records.
    """
    found = []
    for paper in table:
        own = []
        for entry in paper.entries:
            for use in entry.record.get('uses') or ():
                name = label(use)
                if entry.is_result and name is not None:
                    own.append(
                        Relation(name, paper, entry.unit, use.get('place'),
                                 value(use), entry.position))
        # Two texts of one paper can be cited for the same thing.
        own = list(dict.fromkeys(own))
        own.sort(key=lambda relation: wording.RELATIONS.index(relation.label))
        found += own
    return found
