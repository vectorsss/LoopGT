"""The sources that a Reviewer could not read, in the records of a claim.

The Researcher writes the source records of a result (``sources``) before the
review. The Reviewer may list a source that it could not read and that has no
record yet. It then gives the record in its review, in the section
``RECORDS_HEADING``: one fenced block with a JSON list
(``agents/roles/reviewer.md``). The pipeline appends these records to
``sources.json`` in the review commit, where the file may only gain sources
that were not read in full (``sources.appends_unread``), so that each entry of
``unverified_sources`` has its record.

``unverified_sources`` becomes exactly the sources that the review lists as
not read in full. One whose record says that the Researcher read it is among
them: with an outside contributor, the word of the record's writer is what is
not trusted. An entry of the Researcher, or of an earlier round, that this
Reviewer read is not.
"""

from collections.abc import Iterable, Sequence
import dataclasses
import pathlib
import re

from loopgt.records import citations
from loopgt.records import sources

# The section of review.md that gives the records.
RECORDS_HEADING = 'Source records'

_BLOCK = re.compile(r'^[ \t]*```[a-z]*[ \t]*\n(.*?)^[ \t]*```', re.M | re.S)


@dataclasses.dataclass(frozen=True)
class Recorded:
    """What was recorded of the sources of a review.

    Attributes:
        unverified: The new ``unverified_sources``.
        appended: Whether records were appended to ``sources.json``.
        problems: What could not be recorded.
    """
    unverified: list[str]
    appended: bool = False
    problems: tuple[str, ...] = ()


def given(section: str | None) -> list[sources.Record]:
    """Reads the records that a review gives.

    Args:
        section: The text of the section ``RECORDS_HEADING``, or None.

    Returns:
        The records of its fenced block, or none if it has no block.

    Raises:
        sources.SourcesError: If the block is not a JSON list of objects.
    """
    block = _BLOCK.search(section + '\n') if section else None
    return sources.parse_list(block.group(1)) if block else []


def _new_records(
        records: Sequence[sources.Record], found: Iterable[sources.Record]
) -> tuple[list[sources.Record], list[str]]:
    """Selects the records of a review that can be appended.

    Args:
        records: The claim's records.
        found: The records that the review gives.

    Returns:
        The records to append, and one message per record that cannot be. A
        record of a source that the claim already has is passed over.
    """
    new: list[sources.Record] = []
    refused = []
    known = {
        identifier for source in records
        for identifier in sources.identifiers(source)
    }
    for source in found:
        wrong = sources.problems([source], result=True, complete=True)
        if not wrong and source['read'] == sources.FULL:
            wrong = [
                f'source 1 ({sources.label(source)}): it was read in full, so '
                'it is not unverified'
            ]
        if wrong:
            refused += wrong
        elif source not in records and known.isdisjoint(
                sources.identifiers(source)):
            new.append(source)
            known.update(sources.identifiers(source))
    return new, refused


def record(directory: pathlib.Path, section: str | None, listed: Iterable[str],
           found: Iterable[str] | None) -> Recorded:
    """Records the sources of a review.

    Args:
        directory: The result's directory. Its ``sources.json`` gains the
            records that the review gives and that the claim lacks.
        section: The text of the review's section ``RECORDS_HEADING``, or
            None.
        listed: The ``unverified_sources`` so far. They are replaced.
        found: The sources that the review lists as unverified, or None if it
            does not say which they are. Then ``listed`` stays.

    Returns:
        What was recorded.
    """
    unverified = list(listed) if found is None else citations.distinct(found)
    path = directory / sources.FILE_NAME
    where = f'{directory.name}: '
    try:
        records = sources.parse(path.read_text(encoding='utf-8'))
    except FileNotFoundError:
        return Recorded(
            unverified,
            problems=(f'{where}{sources.FILE_NAME} is missing, so the claim '
                      'has no source records',))
    except sources.SourcesError as error:
        return Recorded(unverified,
                        problems=(f'{where}{sources.FILE_NAME}: {error}',))
    try:
        new, refused = _new_records(records, given(section))
    except sources.SourcesError as error:
        new, refused = [], [str(error)]
    if new:
        path.write_text(sources.render([*records, *new]), encoding='utf-8')
    return Recorded(unverified,
                    appended=bool(new),
                    problems=tuple(f'{where}the review\'s section '
                                   f'"{RECORDS_HEADING}": {problem}'
                                   for problem in refused))
