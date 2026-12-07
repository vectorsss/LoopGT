"""Source records: what a result or a model cites, as data.

Every result and every model lists its sources in a file of its own,
``results/<id>/sources.json`` and ``domains/<d>/sources.json``::

    {
      "sources": [
        {
          "authors": ["<name>", ...],
          "title": "<title>",
          "venue": "<journal, proceedings, series or publisher>",
          "year": 2005,
          "doi": "10.1145/1060590.1060600" or null,
          "arxiv": "1110.5439" or null,
          "links": ["https://...", ...],
          "read": "full | abstract | quoted | none",
          "note": "<free text, optional>",
          "full_names": ["<name>" or null, ...],
          "uses": [
            {"role": "<see ROLES>", "place": "Theorem 1.1", "value": "13/9",
             "improved_to": "> 59/40"}
          ]
        }
      ]
    }

``docs/source_records.md`` explains the fields to their writer. In short:

* A record describes one text. A preprint and the published version are two
  records if the difference matters, for example because only one was read.
* ``links`` are places where the text can be read, an open copy first.
* ``read`` is how far the writer of the record read the text, the Researcher
  of a result or the Modeler of a model: ``READ``.
* ``uses``, in the records of a result only, is what the source is to the
  result, with the place in the source and the value where there is one. A
  source that is none of ``ROLES`` has an empty list and a ``note`` that says
  why it is cited.
* ``full_names``, optional, gives the full name of each author, in the order
  of ``authors``, as the text or the Crossref record of its DOI prints it, and
  null where neither confirms one (``full_name_problems``).
* Two fields of a use are optional and say what the result does with it:
  ``improved_to``, of a bound that the result improves, is the bound that it
  proves in place of ``value``; ``answered``, of a question that the result
  answers, is one of ``ANSWERED``.

Complete and incomplete records
===============================

A record is *complete* if no field is empty that must not be
(``problems``, with ``complete``). New units need complete records. Records
that are added to a unit which is already sealed or frozen may leave a field
empty that nobody could confirm: guessing it would be worse.

Unverified sources
==================

Every entry of ``unverified_sources`` in ``result.json`` is free text. It must
match a record (``unverified_problems``). ``matches`` decides by the DOI, the
arXiv id or the title. How far the record says that the text was read does not
matter: an entry is what the Reviewer of record could not read in full, and a
record says only what its writer read.

Files that only grow
====================

Two checks allow a file to grow where it may not change otherwise:
``only_adds`` for units that are already protected, and ``appends_unread`` for
the review commit of a round, in which the pipeline adds the sources that the
Reviewer could not read (``claim_review``).

This module reads no git history and needs no network. Whether an identifier
belongs to the text is for its reader to check.
"""

from collections.abc import Callable, Iterable, Sequence
import json
import pathlib
import re
from typing import Any
import unicodedata
import urllib.parse

from loopgt.core import domains
from loopgt.core import paths
from loopgt.records import citations

FILE_NAME = 'sources.json'
# A challenge's list of the sources that its review could not read in full
# (``unverified_path``), and its key.
UNVERIFIED_NAME = 'unverified.json'
UNVERIFIED_KEY = 'unverified_sources'

FULL = 'full'
ABSTRACT = 'abstract'
QUOTED = 'quoted'
NONE = 'none'
# How far the writer of a record read the text: all of it, its abstract, what
# another paper quotes of it, or nothing.
READ = (FULL, ABSTRACT, QUOTED, NONE)

UPPER_BOUND = 'upper_bound'
LOWER_BOUND = 'lower_bound'
POSES_QUESTION = 'poses_question'
# It already contains the result, or the part of it that ``value`` says.
CONTAINS_RESULT = 'contains_result'
# What a source is to a result.
ROLES = (
    'model',  # The source of the model.
    UPPER_BOUND,
    LOWER_BOUND,
    POSES_QUESTION,
    'construction',  # A construction that the result uses.
    CONTAINS_RESULT,
)
_BOUNDS = frozenset({UPPER_BOUND, LOWER_BOUND})
# The roles whose use needs a value: a bound, and which part of the result a
# source already contains.
_VALUED = _BOUNDS | {CONTAINS_RESULT}

ANSWERED_FULL = 'full'
ANSWERED_PART = 'part'
# How much of a question a result answers.
ANSWERED = (ANSWERED_FULL, ANSWERED_PART)

_LIST_KEY = 'sources'
_FIELDS = ('authors', 'title', 'venue', 'year', 'doi', 'arxiv', 'links', 'read')
_NOTE = 'note'
FULL_NAMES = 'full_names'
# The optional fields of a record.
_OPTIONAL = (_NOTE, FULL_NAMES)
_USES = 'uses'
_USE_FIELDS = ('role', 'place', 'value')
IMPROVED_TO = 'improved_to'
ANSWERED_KEY = 'answered'
# The optional fields of a use, and the roles that may have them.
_USE_ROLES = {
    IMPROVED_TO: (LOWER_BOUND, UPPER_BOUND),
    ANSWERED_KEY: (POSES_QUESTION,),
}
# Fields that are empty as [], not as null.
_LISTS = frozenset({'authors', 'links', _USES})
# Fields that a complete record does not leave empty.
_REQUIRED = ('authors', 'title', 'venue', 'year', 'links', 'read')

_YEARS = range(1600, 2200)
_DOI = re.compile(r'10\.\d{4,9}(?:\.\d+)*/\S+')
_ARXIV = re.compile(r'(?:\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Z]{2})?/\d{7})(?:v\d+)?')
# An arXiv id in running text, after the word that introduces it.
_ARXIV_IN_TEXT = re.compile(
    r'arxiv(?:\.org/(?:abs|pdf)/|[:\s]\s*)'
    r'(\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Z]{2})?/\d{7})', re.IGNORECASE)
_ARXIV_VERSION = re.compile(r'v\d+$')
# The initials before a surname: "J.", "J.-P.", or one letter.
_INITIALS = re.compile(r'(?:\w\.-?)+|\w')

Record = dict[str, Any]


class SourcesError(ValueError):
    """A file is not a list of source records."""


def result_path(result_id: str) -> str:
    """Returns where a result's records are, from the repository root."""
    return f'{paths.RESULTS_DIR}/{result_id}/{FILE_NAME}'


def model_path(domain: str) -> str:
    """Returns where a model's records are, from the repository root."""
    return f'{paths.DOMAINS_DIR}/{domain}/{FILE_NAME}'


def challenge_path(domain: str, question: str) -> str:
    """Returns where a challenge's records are, from the repository root:
    beside its calibration, in ``challenges/<question>/``."""
    return f'{paths.DOMAINS_DIR}/{domain}/challenges/{question}/{FILE_NAME}'


def unverified_path(domain: str, question: str) -> str:
    """Returns where the sources that a challenge's review could not read in
    full are listed (``read_unverified``)."""
    return (f'{paths.DOMAINS_DIR}/{domain}/challenges/{question}/'
            f'{UNVERIFIED_NAME}')


def read_unverified(text: str) -> list[str]:
    """Reads a challenge's list of unverified sources: an object with the one
    key ``unverified_sources``, a list of citations.

    Raises:
        SourcesError: If it is not one.
    """
    found = _load(text)
    entries = found.get(UNVERIFIED_KEY) if isinstance(found, dict) else None
    if (not isinstance(found, dict) or set(found) != {UNVERIFIED_KEY} or
            not isinstance(entries, list) or
            not all(isinstance(entry, str) and entry for entry in entries)):
        raise SourcesError(
            f'must be an object with the one key "{UNVERIFIED_KEY}", a list '
            'of citations')
    return list(entries)


def render_unverified(entries: Sequence[str]) -> str:
    """Writes a challenge's list of unverified sources."""
    return json.dumps(
        {UNVERIFIED_KEY: list(entries)}, indent=2, ensure_ascii=False) + '\n'


def _no_duplicates(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    """Builds a JSON object and refuses a key that occurs twice."""
    found = dict(pairs)
    if len(found) != len(pairs):
        keys = [key for key, _ in pairs]
        twice = sorted({key for key in keys if keys.count(key) > 1})
        raise SourcesError(f'the key "{twice[0]}" occurs twice in an object')
    return found


def _load(text: str) -> object:
    """Reads JSON; raises SourcesError for anything else."""
    try:
        return json.loads(text, object_pairs_hook=_no_duplicates)
    except SourcesError:
        raise
    except (ValueError, RecursionError) as error:
        raise SourcesError(f'not JSON: {error}') from error


def parse(text: str) -> list[Record]:
    """Reads the records of a ``sources.json``.

    Args:
        text: The file's content.

    Returns:
        The records, not checked any further (``problems``).

    Raises:
        SourcesError: If the content is not a list of JSON objects under the
            one key ``sources``.
    """
    found = _load(text)
    if not isinstance(found, dict) or set(found) != {_LIST_KEY}:
        raise SourcesError(f'must be an object with the one key "{_LIST_KEY}"')
    return _records(found[_LIST_KEY])


def _records(value: object) -> list[Record]:
    """Checks that a JSON value is a list of objects."""
    if not isinstance(value, list) or not all(
            isinstance(item, dict) for item in value):
        raise SourcesError(f'"{_LIST_KEY}" must be a list of objects')
    return value


def parse_list(text: str) -> list[Record]:
    """Reads records that stand in a JSON list of their own.

    Args:
        text: A JSON list, as a review gives it (``claim_review``).

    Returns:
        The records, not checked any further (``problems``).

    Raises:
        SourcesError: If the text is not a list of JSON objects.
    """
    return _records(_load(text))


def render(records: Sequence[Record]) -> str:
    """Returns the content of a ``sources.json``."""
    return json.dumps({_LIST_KEY: list(records)}, indent=2,
                      ensure_ascii=False) + '\n'


def label(record: Record) -> str:
    """Names a record in a message."""
    title = record.get('title')
    return f'"{title}"' if isinstance(title, str) and title else 'no title'


def _is_text(value: object) -> bool:
    """Whether a value is one nonempty line without space around it."""
    return (isinstance(value, str) and bool(value) and
            value == ' '.join(value.split()))


def _is_link(value: object) -> bool:
    if not isinstance(value, str) or any(char.isspace() for char in value):
        return False
    try:
        parts = urllib.parse.urlsplit(value)
        return parts.scheme in ('http', 'https') and '.' in (parts.hostname or
                                                             '')
    except ValueError:
        return False


def _is_doi(value: object) -> bool:
    return (isinstance(value, str) and bool(_DOI.fullmatch(value)) and
            citations.doi(value) == value.lower())


def _is_arxiv(value: object) -> bool:
    return isinstance(value, str) and bool(_ARXIV.fullmatch(value))


def _is_year(value: object) -> bool:
    return (isinstance(value, int) and not isinstance(value, bool) and
            value in _YEARS)


def _list_of(check: Callable[[object], bool], value: object) -> bool:
    return (isinstance(value, list) and all(check(item) for item in value) and
            len({str(item) for item in value}) == len(value))


# The form of each field that is not empty, and how a message describes it.
_FORMS = {
    'authors':
        (lambda value: _list_of(_is_text, value), 'a list of names, each once'),
    'title': (_is_text, 'one line of text'),
    'venue': (_is_text, 'one line of text'),
    'year': (_is_year, 'a year, as a number'),
    'doi': (_is_doi, 'a DOI like "10.1145/1060590.1060600", without a URL'),
    'arxiv': (_is_arxiv, 'an arXiv id like "1110.5439" or "1701.07614v1"'),
    'links': (lambda value: _list_of(_is_link, value),
              'a list of http or https links, each once'),
    'read': (lambda value: value in READ, f'one of {", ".join(READ)}'),
    _NOTE: (_is_text, 'one line of text'),
    FULL_NAMES: (lambda value: isinstance(value, list) and all(
        name is None or _is_text(name) for name in value),
                 'a list with a name, or null, for each author'),
}
_USE_FORMS = {
    'role': (lambda value: value in ROLES, f'one of {", ".join(ROLES)}'),
    'place': (_is_text, 'one line of text'),
    'value': (_is_text, 'one line of text'),
    IMPROVED_TO: (_is_text, 'one line of text'),
    ANSWERED_KEY:
        (lambda value: value in ANSWERED, f'one of {", ".join(ANSWERED)}'),
}


def _is_empty(value: object) -> bool:
    return value is None or value == []


def empty_fields(record: Record) -> list[str]:
    """Lists the fields of a record that a complete record has filled in.

    Args:
        record: A well-formed record.

    Returns:
        The names of the empty ones; ``uses.place`` and ``uses.value`` for a
        use without a place, or of a bound or a ``contains_result`` without
        a value.
    """
    found = [field for field in _REQUIRED if _is_empty(record.get(field))]
    for use in record.get(_USES) or []:
        if _is_empty(use.get('place')):
            found.append(f'{_USES}.place')
        if use.get('role') in _VALUED and _is_empty(use.get('value')):
            found.append(f'{_USES}.value')
    return list(dict.fromkeys(found))


def _form_problems(item: Record, forms: dict, required: Sequence[str],
                   optional: Sequence[str]) -> list[str]:
    """Checks the keys of an object and the form of their values."""
    found = [f'lacks "{key}"' for key in required if key not in item]
    found += [
        f'has the unknown field "{key}"' for key in item
        if key not in required and key not in optional
    ]
    for key, (check, form) in forms.items():
        if key not in item or check(item[key]):
            continue
        if key in optional:
            found.append(f'"{key}" must be {form}, or left out')
        elif key in _LISTS or item[key] is not None:
            found.append(f'"{key}" must be {form}')
    return found


def _outcome_problems(use: dict[str, Any]) -> list[str]:
    """Checks that the optional fields of a use belong to its role."""
    found = [
        f'a use with the role "{use.get("role")}" has "{key}", which only '
        f'{" and ".join(roles)} can have'
        for key, roles in _USE_ROLES.items()
        if key in use and use.get('role') not in roles
    ]
    if IMPROVED_TO in use and not found:
        if _is_empty(use.get('value')):
            found.append(f'a use has "{IMPROVED_TO}" but no "value" that it '
                         'improves')
        elif use[IMPROVED_TO] == use['value']:
            found.append(f'a use has the same "{IMPROVED_TO}" and "value"')
    return found


def _use_problems(record: Record) -> list[str]:
    """Checks what a source is to its result."""
    uses = record.get(_USES)
    if not isinstance(uses, list) or not all(
            isinstance(use, dict) for use in uses):
        return [f'"{_USES}" must be a list of objects']
    found = []
    for use in uses:
        found += [
            f'a use {problem}' for problem in _form_problems(
                use, _USE_FORMS, _USE_FIELDS, tuple(_USE_ROLES))
        ]
        if 'role' in use and _is_empty(use['role']):
            found.append('a use has no role')
        found += _outcome_problems(use)
    # The optional fields say what the result does with a use, so they do not
    # make it another use.
    keys = {json.dumps([use.get(key) for key in _USE_FIELDS]) for use in uses}
    if len(keys) != len(uses):
        found.append('a use occurs twice')
    if not uses and not record.get(_NOTE):
        found.append(
            f'"{_USES}" is empty, so "{_NOTE}" must say why the source is '
            'cited')
    return found


def _words(text: str) -> list[str]:
    """Returns a name as lower-case words without accents and punctuation."""
    plain = ''.join(char for char in unicodedata.normalize('NFKD', text)
                    if not unicodedata.combining(char))
    return ''.join(
        char if char.isalnum() else ' ' for char in plain.casefold()).split()


def _surname(author: str) -> list[str]:
    """Returns the words of the surname of a name as ``authors`` gives it.

    The surname is what follows the initials, "de Jong" in "J. de Jong", or
    the last word of a name without initials.
    """
    words = author.split()
    start = 0
    while start < len(words) - 1 and _INITIALS.fullmatch(words[start]):
        start += 1
    return _words(' '.join(words[start or len(words) - 1:]))


def surname_words(author: str) -> list[str]:
    """Returns the words of an author's surname, lower case, without accents
    and punctuation (``_surname``)."""
    return _surname(author)


def full_name_problems(record: Record) -> list[str]:
    """Checks the full names of a record against its authors.

    Args:
        record: A record whose ``authors`` and ``full_names`` are well formed.

    Returns:
        One message per problem: a list of another length than ``authors``,
        or a full name that does not end with the surname of its author or
        does not start with the author's initial.
    """
    authors, names = record.get('authors'), record.get(FULL_NAMES)
    if not isinstance(authors, list) or not isinstance(names, list):
        return []
    if len(names) != len(authors):
        return [
            f'"{FULL_NAMES}" has {len(names)} entries for {len(authors)} '
            'authors'
        ]
    found = []
    for number, (author, name) in enumerate(zip(authors, names), 1):
        if name is None or not isinstance(author, str):
            continue
        words, surname = _words(name), _surname(author)
        if not surname or words[-len(surname):] != surname:
            found.append(f'full name {number}, "{name}", does not end with '
                         f'the surname of "{author}"')
        elif not _words(author) or words[0][0] != _words(author)[0][0]:
            found.append(f'full name {number}, "{name}", does not start with '
                         f'the initial of "{author}"')
    return found


def _record_problems(record: Record, result: bool, complete: bool) -> list[str]:
    """Checks one record."""
    required = _FIELDS + ((_USES,) if result else ())
    found = _form_problems(record, _FORMS, required, _OPTIONAL)
    if not found:
        found += full_name_problems(record)
    if result and _USES in record:
        found += _use_problems(record)
    if complete and not found:
        found += [f'"{field}" is empty' for field in empty_fields(record)]
    return found


def identifiers(record: Record) -> list[str]:
    """Returns the DOI and the arXiv id of a record, in one spelling each."""
    found = []
    if _is_doi(record.get('doi')):
        found.append(f'DOI {record["doi"].lower()}')
    if _is_arxiv(record.get('arxiv')):
        found.append(f'arXiv id {_ARXIV_VERSION.sub("", record["arxiv"])}')
    return found


def problems(records: Sequence[Record], result: bool,
             complete: bool) -> list[str]:
    """Checks the records of a unit.

    Args:
        records: The records (``parse``).
        result: Whether they are a result's, which say what each source is to
            it, or a model's.
        complete: Whether every record must be complete (module docstring).

    Returns:
        One message per problem.
    """
    found = []
    if complete and not records:
        found.append('lists no source')
    seen: dict[str, int] = {}
    for number, record in enumerate(records, 1):
        where = f'source {number} ({label(record)})'
        found += [
            f'{where}: {problem}'
            for problem in _record_problems(record, result, complete)
        ]
        for identifier in identifiers(record):
            if identifier in seen:
                found.append(f'{where}: source {seen[identifier]} has the '
                             f'{identifier} too')
            seen.setdefault(identifier, number)
    return found


def _title_in(entry: str, record: Record) -> bool:
    """Whether an entry names the title and an author of a record."""
    title, authors = record.get('title'), record.get('authors')
    if not isinstance(title, str) or not isinstance(authors, list):
        return False
    words = citations.normalise(entry)
    wanted = citations.normalise(title)
    if not wanted or f' {wanted} ' not in f' {words} ':
        return False
    names = [citations.normalise(str(author)).split() for author in authors]
    return not names or any(
        name and name[-1] in words.split() for name in names)


def matches(entry: str, record: Record) -> bool:
    """Whether an entry of ``unverified_sources`` names a record's source.

    Args:
        entry: The entry, which starts with a citation.
        record: A record.

    Returns:
        If the entry has a DOI, whether it is the record's. Otherwise, if it
        has an arXiv id, whether that is the record's. Otherwise whether the
        entry contains the record's title and the last name of one of its
        authors.
    """
    identifier = citations.doi(entry)
    if identifier is not None:
        own = record.get('doi')
        return isinstance(own, str) and own.lower() == identifier
    found = _ARXIV_IN_TEXT.search(entry)
    if found is not None:
        own = record.get('arxiv')
        return (isinstance(own, str) and
                _ARXIV_VERSION.sub('', own).lower() == found.group(1).lower())
    return _title_in(entry, record)


def unverified_problems(entries: Iterable[str],
                        records: Sequence[Record]) -> list[str]:
    """Checks ``unverified_sources`` against the records of a result.

    Args:
        entries: The entries of ``unverified_sources``.
        records: The result's records.

    Returns:
        One message per entry that matches no record.
    """
    return [
        f'no record for the unverified source "{entry}"' for entry in entries
        if not any(matches(entry, record) for record in records)
    ]


def _adds_to(before: object, after: object) -> bool:
    """Whether a value only fills in what was empty."""
    if _is_empty(before):
        return True
    if isinstance(before, dict) and isinstance(after, dict):
        return all(key in after and _adds_to(value, after[key])
                   for key, value in before.items())
    if isinstance(before, list) and isinstance(after, list):
        return len(after) >= len(before) and all(
            _adds_to(old, new) for old, new in zip(before, after))
    return type(before) is type(after) and before == after


def only_adds(before: Sequence[Record], after: Sequence[Record]) -> bool:
    """Whether records only grow: nothing is changed, moved or removed.

    Args:
        before: The earlier records.
        after: The later ones.

    Returns:
        Whether every earlier record is still there, in its place, with every
        field that was not empty as it was. New records, new list items and
        fields that were empty before may be added.
    """
    return _adds_to(list(before), list(after))


def appends_unread(before: Sequence[Record], after: Sequence[Record]) -> bool:
    """Whether records only gain sources at the end that were not read in full.

    Args:
        before: The earlier records.
        after: The later ones.

    Returns:
        Whether the earlier records are unchanged, and every record after them
        is of a text that its writer did not read in full.
    """
    count = len(before)
    return list(after[:count]) == list(before) and all(
        record.get('read') in READ and record['read'] != FULL
        for record in after[count:])


def file_problems(text: str, result: bool, complete: bool) -> list[str]:
    """Checks the content of a ``sources.json`` (``problems``)."""
    try:
        return problems(parse(text), result, complete)
    except SourcesError as error:
        return [str(error)]


def model_problems(root: pathlib.Path, complete: Iterable[str]) -> list[str]:
    """Checks the records of every model that has some.

    Args:
        root: Repository root.
        complete: The models whose records must be complete: the drafts.

    Returns:
        One message per problem, with the path of the file.
    """
    drafts = set(complete)
    found = []
    for name in domains.list_names(root):
        path = root / model_path(name)
        if path.is_file():
            found += [
                f'{model_path(name)}: {problem}' for problem in file_problems(
                    path.read_text(encoding='utf-8', errors='replace'), False,
                    name in drafts)
            ]
    return found


def result_problems(root: pathlib.Path, result_id: str,
                    unverified: Iterable[str], complete: bool) -> list[str]:
    """Checks the records of a result, if it has some.

    Args:
        root: Repository root.
        result_id: The result.
        unverified: Its ``unverified_sources``.
        complete: Whether its records must be complete: it is a draft.

    Returns:
        One message per problem.
    """
    path = root / result_path(result_id)
    if not path.is_file():
        return []
    try:
        records = parse(path.read_text(encoding='utf-8', errors='replace'))
    except SourcesError as error:
        return [f'{FILE_NAME}: {error}']
    found = problems(records, True, complete)
    found += unverified_problems(unverified, records)
    return [f'{FILE_NAME}: {problem}' for problem in found]
