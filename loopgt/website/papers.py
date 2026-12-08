"""The paper table: one entry per paper, over every ``sources.json``.

Two records are of one paper if they have

1.  the same DOI;
2.  else the same arXiv id, ignoring the version;
3.  else the same normalised title and the same surnames of the authors.

"Else" means that the earlier rules do not decide. Rule 3 joins two records
with different DOIs: a conference version and its journal version are one
paper with two texts, the journal's first (``_rank``). It does not join two
different arXiv ids, which may be two papers, and the table does not guess.
A record without a DOI and an arXiv id joins the paper that has its title and
authors, so a preprint and its published version are one paper. If several
papers have them, it stays alone.

``Table.lookalikes`` lists the pairs that look like one paper and were not
joined, for a person to look at.

Slugs
=====

The slug of a paper must not change when a record is added elsewhere. It comes
from the surnames and the title of that record of the paper which entered the
repository first (``Entry.seen``), and a later paper with the same slug gets a
number. A record that is added later therefore changes neither. Papers that
would have the same label, the same surnames and year, get a letter each in
the same order: "Hao and Michini (2024a)".
"""

from collections.abc import Iterable, Sequence
import dataclasses
import difflib
import itertools
import re
import string
from typing import Any

from loopgt.records import sources
from loopgt.website import text

Record = dict[str, Any]
# The normalised title and the surnames.
Key = tuple[str, tuple[str, ...]]

_ARXIV_VERSION = re.compile(r'v\d+$')
# DataCite's DOIs of arXiv: they name a preprint, not a published text.
_ARXIV_DOI = '10.48550/'
_PREPRINT = re.compile(r'\b(?:arxiv|preprint|working paper|technical report)\b',
                       re.IGNORECASE)
_INITIALS = re.compile(r'(?:\w\.-?)+|\w')
_PARTICLES = frozenset(
    'af al bin da dal de del della den der di do dos du el la le ten ter van '
    'vom von zu zum zur'.split())
_MAX_SLUG = 120
# How alike two titles by the same authors must be to be reported.
_ALIKE = 0.85
# The better reading first.
_READ_ORDER = {value: rank for rank, value in enumerate(sources.READ)}


@dataclasses.dataclass(frozen=True, eq=False)
class Entry:
    """A source record, where it stands.

    Attributes:
        record: The record.
        unit: The id of the result or the name of the model that lists it.
        is_result: Whether ``unit`` is a result.
        position: Its position in the file.
        seen: When a record with its title and authors entered the repository,
            as a number that is larger for a later one.
    """
    record: Record
    unit: str
    is_result: bool
    position: int = 0
    seen: int = 0

    @property
    def order(self) -> tuple:
        """The entries in a fixed order, by age."""
        return (self.seen, not self.is_result, self.unit, self.position)


@dataclasses.dataclass(frozen=True)
class Text:
    """One text of a paper, for example its preprint.

    Attributes:
        title: Its title.
        venue: Its venue with the year, or None.
        doi: Its DOI.
        arxiv: Its arXiv id.
        links: Where it can be read.
        read: The best reading on record.
    """
    title: str
    venue: str | None
    doi: str | None
    arxiv: str | None
    links: tuple[str, ...]
    read: str | None


@dataclasses.dataclass(frozen=True, eq=False)
class Paper:
    """A paper.

    Attributes:
        slug: Its name in addresses.
        title: The title of its first text.
        authors: The authors of its first text.
        year: The year of its first text that has one.
        texts: Its texts, the published one first.
        entries: The records it was joined from, by age.
        read: How far it was read: the best reading of all records.
        full_names: The full name of each of ``authors`` that some record of
            the paper gives, or None.
        letter: What tells it apart from other papers of the same authors
            and year in ``label``, ``a``, ``b`` and so on (``_lettered``);
            '' if there are none.
    """
    slug: str
    title: str
    authors: tuple[str, ...]
    year: int | None
    texts: tuple[Text, ...]
    entries: tuple[Entry, ...]
    read: str | None
    full_names: tuple[str | None, ...] = ()
    letter: str = ''

    @property
    def names(self) -> tuple[str, ...]:
        """The authors, each by its full name where there is one."""
        return tuple(full or author for author, full in itertools.zip_longest(
            self.authors, self.full_names[:len(self.authors)]))

    @property
    def label(self) -> str:
        """The paper in a sentence: "Hao and Michini (2026)", or "(2026a)"
        beside another paper of theirs of that year."""
        names = [surname(author) for author in self.authors]
        who = f'{names[0]} et al.' if len(names) > 3 else text.listing(names)
        who = who or self.title
        return f'{who} ({self.year}{self.letter})' if self.year else who

    @property
    def venue(self) -> str | None:
        """The venue of the first text."""
        return self.texts[0].venue

    def entries_of(self, unit: str, is_result: bool) -> list[Entry]:
        """Returns the records of the paper in one result or model."""
        return [
            entry for entry in self.entries
            if entry.unit == unit and entry.is_result == is_result
        ]


@dataclasses.dataclass(frozen=True)
class Table:
    """The papers.

    Attributes:
        papers: The papers, by slug.
        lookalikes: The pairs that look like one paper, with the reason.
    """
    papers: tuple[Paper, ...]
    lookalikes: tuple[tuple[Paper, Paper, str], ...]

    def paper_of(self, entry: Entry) -> Paper:
        """Returns the paper that a record was joined into."""
        for paper in self.papers:
            if any(found is entry for found in paper.entries):
                return paper
        raise KeyError(entry.unit)


def surname(author: str) -> str:
    """Returns the surname of a name, with its particles: "de Jong"."""
    words = author.split()
    start = 0
    while start < len(words) - 1 and _INITIALS.fullmatch(words[start]):
        start += 1
    if start:
        return ' '.join(words[start:])
    start = max(len(words) - 1, 0)
    while start > 1 and words[start - 1] in _PARTICLES:
        start -= 1
    return ' '.join(words[start:])


def key(record: Record) -> Key | None:
    """Returns the normalised title and surnames of a record.

    The surnames are the last words of the names, so "J. de Jong" and "Jasper
    de Jong" agree, in alphabetical order. None without a title or an author.
    """
    title = text.fold(record.get('title') or '')
    names = [
        text.fold(author).split() for author in record.get('authors') or ()
    ]
    surnames = tuple(sorted(name[-1] for name in names if name))
    return (title, surnames) if title and surnames else None


def _doi(record: Record) -> str | None:
    value = record.get('doi')
    return value.lower() if value else None


def _arxiv(record: Record) -> str | None:
    value = record.get('arxiv')
    return _ARXIV_VERSION.sub('', value).lower() if value else None


class _Group:
    """Records that are of one paper."""

    def __init__(self, entries: Iterable[Entry]):
        self.entries = sorted(entries, key=lambda entry: entry.order)

    def values(self, read) -> frozenset:
        """Returns what a function finds in the records, without None."""
        found = {read(entry.record) for entry in self.entries}
        return frozenset(found - {None})

    @property
    def has_id(self) -> bool:
        """Whether some record has a DOI or an arXiv id."""
        return bool(self.values(_doi) or self.values(_arxiv))


def _conflict(groups: Sequence[_Group]) -> bool:
    """Whether groups have different arXiv ids. Different DOIs do not
    conflict: with one title and authors, they are versions of one paper."""
    return len(
        frozenset().union(*(group.values(_arxiv) for group in groups))) > 1


def _join(groups: list[_Group], joined: Sequence[_Group]) -> list[_Group]:
    """Returns groups with some of them made one."""
    if len(joined) < 2:
        return groups
    rest = [group for group in groups if group not in joined]
    return rest + [
        _Group(itertools.chain(*(group.entries for group in joined)))
    ]


def _by_identifier(groups: list[_Group]) -> list[_Group]:
    """Joins the groups that share a DOI, then those that share an arXiv id."""
    for read in (_doi, _arxiv):
        values = sorted(
            frozenset().union(*(group.values(read) for group in groups)))
        for value in values:
            groups = _join(groups,
                           [g for g in groups if value in g.values(read)])
    return groups


def _by_key(groups: list[_Group]) -> list[_Group]:
    """Joins the groups that share a title and authors, where that decides."""
    keys = sorted(frozenset().union(*(group.values(key) for group in groups)))
    for each in keys:  # Records without an identifier.
        groups = _join(
            groups,
            [g for g in groups if not g.has_id and each in g.values(key)])
    for each in keys:  # Papers with one.
        sharing = [g for g in groups if g.has_id and each in g.values(key)]
        if not _conflict(sharing):
            groups = _join(groups, sharing)
    for each in keys:
        alone = [g for g in groups if not g.has_id and each in g.values(key)]
        homes = [g for g in groups if g.has_id and each in g.values(key)]
        if len(homes) == 1:
            groups = _join(groups, homes + alone)
    return groups


def _is_published(record: Record) -> bool:
    doi = _doi(record)
    return doi is not None and not doi.startswith(_ARXIV_DOI)


def _is_preprint(record: Record) -> bool:
    return (_doi(record) or '').startswith(_ARXIV_DOI) or bool(
        _PREPRINT.search(record.get('venue') or ''))


def _rank(entry: Entry) -> tuple:
    """Sorts the published text first, then the newer one."""
    record = entry.record
    return (not _is_published(record), _is_preprint(record),
            -(record.get('year') or 0), entry.order)


def venue(record: Record) -> str | None:
    """Returns the venue of a record with its year."""
    place, year = record.get('venue'), record.get('year')
    if not place or not year or str(year) in place:
        return place or (str(year) if year else None)
    return f'{place}, {year}'


def best_read(records: Iterable[Record]) -> str | None:
    """Returns the best reading of some records; None if none is recorded."""
    found = [
        record['read']
        for record in records
        if record.get('read') in _READ_ORDER
    ]
    return min(found, key=_READ_ORDER.__getitem__, default=None)


def _texts(entries: Sequence[Entry]) -> tuple[Text, ...]:
    """Returns the different texts of a paper, the published one first."""
    found: dict[tuple, list[Record]] = {}
    for entry in sorted(entries, key=_rank):
        record = entry.record
        same = (_doi(record), record.get('arxiv'), venue(record))
        found.setdefault(same, []).append(record)
    return tuple(
        Text(title=records[0].get('title') or '',
             venue=venue(records[0]),
             doi=records[0].get('doi'),
             arxiv=records[0].get('arxiv'),
             links=tuple(
                 dict.fromkeys(link
                               for record in records
                               for link in record.get('links') or ())),
             read=best_read(records))
        for records in found.values())


def base_slug(record: Record) -> str:
    """Returns the slug of a record, before it is made unique."""
    names = [surname(author) for author in record.get('authors') or ()]
    if len(names) > 3:
        names = [names[0], 'et al']
    whole = text.slug(' '.join((*names, record.get('title') or '')))
    if len(whole) > _MAX_SLUG:
        whole = whole[:_MAX_SLUG + 1].rsplit('-', 1)[0]
    return whole or 'paper'


def _slugs(groups: Sequence[_Group]) -> list[str]:
    """Returns a slug for each group (module docstring)."""

    def age(number: int) -> tuple:
        group = groups[number]
        oldest = min(entry.seen for entry in group.entries)
        identity = sorted(group.values(_doi) | group.values(_arxiv))
        return oldest, identity, group.entries[0].order

    bases = {}
    for number, group in enumerate(groups):
        bases[number] = min(
            (entry.seen, base_slug(entry.record)) for entry in group.entries)[1]
    taken: dict[str, int] = {}
    slugs = [''] * len(groups)
    for number in sorted(range(len(groups)), key=age):
        base = bases[number]
        taken[base] = taken.get(base, 0) + 1
        slugs[number] = base if taken[base] == 1 else f'{base}-{taken[base]}'
    return slugs


def _name_key(author: str) -> tuple[str, str]:
    """Returns the surname and the initial of an author, folded."""
    return text.fold(surname(author)), text.fold(author)[:1]


def full_names(records: Iterable[Record],
               authors: Sequence[str]) -> tuple[str | None, ...]:
    """Returns the full name of each author that some record gives.

    Args:
        records: The records of a paper, the most trusted first.
        authors: The authors to name.

    Returns:
        For each author, the first full name of an author of a record with the
        same surname and initial, or None.
    """
    found: dict[tuple[str, str], str] = {}
    for record in records:
        given = record.get(sources.FULL_NAMES) or ()
        for author, name in zip(record.get('authors') or (), given):
            if isinstance(author, str) and isinstance(name, str):
                found.setdefault(_name_key(author), name)
    return tuple(found.get(_name_key(author)) for author in authors)


def _paper(group: _Group, slug: str) -> Paper:
    """Returns the paper of a group."""
    first = min(group.entries, key=_rank).record
    texts = _texts(group.entries)
    years = [
        entry.record['year']
        for entry in sorted(group.entries, key=_rank)
        if entry.record.get('year')
    ]
    authors = tuple(first.get('authors') or ())
    ranked = [entry.record for entry in sorted(group.entries, key=_rank)]
    return Paper(slug=slug,
                 title=first.get('title') or slug,
                 authors=authors,
                 full_names=full_names(ranked, authors),
                 year=years[0] if years else None,
                 texts=texts,
                 entries=tuple(group.entries),
                 read=best_read(entry.record for entry in group.entries))


def _lettered(papers: Sequence[Paper]) -> list[Paper]:
    """Gives papers that would have the same label a letter each, in the
    order in which they entered the repository, as slugs get numbers: a
    paper added later does not change the letters of those before it."""
    same: dict[str, list[Paper]] = {}
    for paper in papers:
        if paper.year:
            same.setdefault(paper.label, []).append(paper)
    letters = {}
    for found in same.values():
        if len(found) < 2:
            continue
        found.sort(key=lambda paper:
                   (min(entry.seen for entry in paper.entries), paper.slug))
        for letter, paper in zip(string.ascii_lowercase, found):
            letters[paper.slug] = letter
    return [
        dataclasses.replace(paper, letter=letters[paper.slug])
        if paper.slug in letters else paper for paper in papers
    ]


def _alike(first: Paper, second: Paper) -> str | None:
    """Says why two papers look like one, or returns None."""
    keys = [{key(entry.record)
             for entry in paper.entries} - {None}
            for paper in (first, second)]
    if keys[0] & keys[1]:
        return 'the same title and authors, but other identifiers'
    for (title, surnames), (other, others) in itertools.product(*keys):
        if title == other:
            return 'the same title, and different authors'
        if (surnames == others and difflib.SequenceMatcher(
                None, title, other, autojunk=False).ratio() >= _ALIKE):
            return 'the same authors, and similar titles'
    return None


def table(entries: Iterable[Entry]) -> Table:
    """Joins source records into papers (module docstring).

    Args:
        entries: The records of every result and model.

    Returns:
        The papers and the pairs that look like one.
    """
    groups = [
        _Group([entry])
        for entry in sorted(entries, key=lambda entry: entry.order)
    ]
    groups = _by_key(_by_identifier(groups))
    slugs = _slugs(groups)
    papers = _lettered(
        sorted((_paper(group, slug) for group, slug in zip(groups, slugs)),
               key=lambda paper: paper.slug))
    lookalikes = []
    for first, second in itertools.combinations(papers, 2):
        reason = _alike(first, second)
        if reason is not None:
            lookalikes.append((first, second, reason))
    return Table(tuple(papers), tuple(lookalikes))
