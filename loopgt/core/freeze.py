"""Frozen files: the human-owned part of the repository.

``FROZEN`` lists files that only a human may change: the verification layer,
the review rubric and every reviewed specification. ``lock`` records their
sha256 hashes in ``frozen.lock`` and ``check`` compares the working tree with
that record. Every audit and every certificate check starts with ``check``.

An entry in ``FROZEN`` is one of:

* a file path relative to the repository root;
* a directory path ending in ``/``, which freezes every file below it;
* a glob pattern (``*``, ``?`` or ``[``), expanded relative to the root.

Agents may run ``check``. Only a human runs ``lock``.

``check`` alone trusts ``FROZEN`` and ``frozen.lock`` themselves, and an
agent could rewrite both. Two stronger checks close that gap without relying
on any agent-specific hook:

* ``snapshot`` and ``changed_since`` let the process that launches an agent
  hold the hashes in its own memory and compare them after the agent exits;
* ``check_against_ref`` compares ``FROZEN`` and ``frozen.lock`` with a
  trusted git revision, for CI and for audits of work an agent produced.

Sealed files
============

``sealed.lock`` is the machine-written counterpart of ``frozen.lock``. It
records specifications that were made immutable *without* a human review
(see ``seal.py``), and the evidence recorded about them
(``attestations.py``). It is one JSON object with two sections::

    {"attestations": {"<key>": {...}}, "schema": 2, "units": {"<unit>": {...}}}

*   ``units``: one entry per sealed unit. Its ``files`` are the unit's
    content with their sha256 digests; a reviewed entry names its review
    file and that file's digest under ``review``.
*   ``attestations``: records of evidence, such as the calibration of a
    challenge, each about one version of a unit's content. They are only
    ever appended; a ``revoke`` record withdraws one.

A file without ``schema`` is the format of schema 1, which has no
attestations (transitional: removed in PR C). ``read_lock`` reads both and
never fails open: JSON that does
not read or nests too deep, a section it does not know, a section of the
wrong form, a unit entry or a record whose fields do not have their form
(``parse_lock``) is an error, never an empty lock. ``write_lock``, the only
writer of the file, always writes schema 2.

This module treats sealed files exactly like frozen ones: ``check``
verifies them and a run must not touch them. So it treats the review file
that a seal names. A record of evidence is *in force* while what it is about
is sealed or frozen and the bytes it attests are as it records them: its
material, the files its material imports and its review file
(``record_in_force``), which is decided from recorded hashes alone. The
material and the review file of every record in force are protected too
(``attested_files``): a run that changes one is voided
(``changed_since``: the file is no longer protected), and the gate sees a
change to a file that its base protects.

A change to one of them also puts its record out of force, so ``check``
compares them with a record of their own: the records that the current
seal of their unit rests on (``current_records``), made at its time or
later, or adopted by it, as a seal of the content that a valid record in
force is about writes no second record. ``check`` reports a file of such a
record that changed or is gone, and names the record. Any other record is
history, which ``check`` does not read: a revoked one, one about other
content, one that a later record replaced, and one that rests on the
review of an earlier seal.

Seals are append-only: ``check_against_ref`` accepts new units and new
records but no change to a unit or a record that exists at the trusted
revision, and no lower schema.
"""

from collections.abc import Iterator, Mapping
import contextlib
import dataclasses
import datetime
import hashlib
import json
import pathlib
import re
import stat
import subprocess

LIST_NAME = 'FROZEN'
LOCK_NAME = 'frozen.lock'
SEAL_NAME = 'sealed.lock'

# The schema that ``write_lock`` writes, and every schema ``read_lock``
# reads; schema 1 is transitional: removed in PR C.
SCHEMA = 2
SCHEMAS = (1, 2)
# The kind of a record that withdraws another (``attestations``).
REVOKE = 'revoke'

_GLOB_CHARS = frozenset('*?[')
_IGNORED_NAMES = frozenset({'.DS_Store'})
_IGNORED_DIRS = frozenset({'__pycache__'})
_SECTIONS = frozenset({'schema', 'units', 'attestations'})
_SHA256 = re.compile(r'[0-9a-f]{64}')
# A time with its time zone, in the form of ISO 8601 that seals and records
# note (``read_time``): a date, ``T``, hours, minutes and seconds, a
# fraction of a second or none, and ``Z`` or an offset ``+HH:MM``.
_TIME = re.compile(r'(\d{4})-(\d{2})-(\d{2})T(\d{2}):(\d{2}):(\d{2})'
                   r'(?:\.(\d+))?(Z|[+-]\d{2}:\d{2})')
_MICROSECOND_DIGITS = 6
# How deep ``sealed.lock`` may nest; the records nest five levels.
_MAX_DEPTH = 32
# The fields of a record that hold files with their digests.
_RECORD_FILES = ('content', 'imports', 'files')
# The type of each field of a unit entry, besides its files and imports,
# that the core reads.
_ENTRY_FIELDS = {
    'kind': str,
    'domain': str,
    'sealed_at': str,
    'review': dict,
    'derived': dict,
    # A seal's own audit, legacy, transitional: removed in PR C.
    'calibration': dict,
}


@dataclasses.dataclass(frozen=True)
class Lock:
    """The content of ``sealed.lock``.

    Attributes:
        schema: 1 for the legacy format, which has no attestations
            (transitional: removed in PR C), or 2.
        units: The seal entries, by unit name.
        attestations: The records of evidence, by key.
    """
    schema: int
    units: dict[str, dict]
    attestations: dict[str, dict]


def read_entries(root: pathlib.Path) -> list[str]:
    """Reads the entries of the ``FROZEN`` list.

    Args:
        root: Repository root.

    Returns:
        The entries in file order, without comments and blank lines.
    """
    entries = []
    for line in (root / LIST_NAME).read_text(encoding='utf-8').splitlines():
        entry = line.split('#', 1)[0].strip()
        if entry:
            entries.append(entry)
    return entries


def _is_ignored(path: pathlib.Path) -> bool:
    return (path.name in _IGNORED_NAMES or
            any(part in _IGNORED_DIRS for part in path.parts))


def expand_entries(root: pathlib.Path, entries: list[str]) -> list[str]:
    """Expands ``FROZEN`` entries to individual file paths.

    A plain file entry is kept even when the file does not exist, so that
    ``check`` can report it as missing.

    Args:
        root: Repository root.
        entries: Entries as returned by ``read_entries``.

    Returns:
        Sorted, de-duplicated POSIX paths relative to ``root``.
    """
    files = set()
    for entry in entries:
        if entry.endswith('/'):
            matches = (root / entry).rglob('*')
        elif _GLOB_CHARS & set(entry):
            matches = root.glob(entry)
        else:
            files.add(pathlib.PurePosixPath(entry).as_posix())
            continue
        for match in matches:
            if match.is_file() and not _is_ignored(match):
                files.add(match.relative_to(root).as_posix())
    return sorted(files)


def digest(path: pathlib.Path) -> str:
    """Returns the sha256 hex digest of a file."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def current_digest(root: pathlib.Path, name: str) -> str | None:
    """Returns the digest of a file below the root, or None if there is no
    readable file at that path."""
    path = root / name
    try:
        return digest(path) if path.is_file() else None
    except OSError:
        return None


def is_digest(value: object) -> bool:
    """Whether a value is a sha256 hex digest, as the lock files record
    one."""
    return isinstance(value, str) and _SHA256.fullmatch(value) is not None


def is_digests(value: object) -> bool:
    """Whether a value is an object of path -> sha256 hex digest."""
    return isinstance(value, dict) and all(
        isinstance(name, str) and is_digest(sha) for name, sha in value.items())


def is_path(value: object) -> bool:
    """Whether a value is a path from the root as the lock files record
    one: relative, with ``/`` between its parts, none of them empty, ``.``
    or ``..``."""
    return (isinstance(value, str) and '\\' not in value and
            '\0' not in value and
            all(part not in ('', '.', '..') for part in value.split('/')))


def is_paths(value: object) -> bool:
    """Whether a value is an object of path (``is_path``) -> sha256 hex
    digest."""
    return is_digests(value) and all(is_path(name) for name in value)


def lock(root: pathlib.Path) -> int:
    """Records the hashes of all frozen files. Human only.

    Args:
        root: Repository root.

    Returns:
        The number of files locked.

    Raises:
        FileNotFoundError: If a file listed in ``FROZEN`` does not exist.
    """
    files = expand_entries(root, read_entries(root))
    missing = [name for name in files if not (root / name).is_file()]
    if missing:
        raise FileNotFoundError('Listed in FROZEN but missing: ' +
                                ', '.join(missing))
    hashes = {name: digest(root / name) for name in files}
    (root / LOCK_NAME).write_text(json.dumps(hashes, indent=2, sort_keys=True) +
                                  '\n',
                                  encoding='utf-8')
    return len(hashes)


def frozen_locked(root: pathlib.Path) -> dict[str, str]:
    """Returns the locked digest of every file listed in ``FROZEN``.

    Args:
        root: Repository root.

    Returns:
        The files that are both listed in ``FROZEN`` and keys of
        ``frozen.lock``, with the digest that ``frozen.lock`` records. Empty
        if either file is missing or ``frozen.lock`` is not an object of
        digests.
    """
    try:
        locked = json.loads((root / LOCK_NAME).read_text(encoding='utf-8'))
        listed = expand_entries(root, read_entries(root))
    except (OSError, ValueError):
        return {}
    if not is_digests(locked):
        return {}
    return {name: locked[name] for name in listed if name in locked}


def _object_of_objects(value: object, name: str) -> dict[str, dict]:
    """Checks a section of ``sealed.lock``: an object of objects."""
    if not isinstance(value, dict) or not all(
            isinstance(key, str) and isinstance(item, dict)
            for key, item in value.items()):
        raise ValueError(f'{SEAL_NAME} is unreadable: "{name}" is not an '
                         'object of objects')
    return value


def _nests_within(value: object, limit: int) -> bool:
    """Whether a value read from JSON nests no deeper than a limit."""
    todo = [(value, 1)]
    while todo:
        item, depth = todo.pop()
        if depth > limit:
            return False
        if isinstance(item, dict):
            todo += [(child, depth + 1) for child in item.values()]
        elif isinstance(item, list):
            todo += [(child, depth + 1) for child in item]
    return True


def _is_text_list(value: object) -> bool:
    return isinstance(value, list) and all(
        isinstance(item, str) for item in value)


def _entry_problem(name: str, entry: dict) -> str | None:
    """Says why the unit entry of a unit in ``sealed.lock`` does not have
    its form, or returns None. Its other fields are the readers' to
    judge."""
    # Imports are optional, transitional: removed in PR C.
    for field in ('files', *(('imports',) if 'imports' in entry else ())):
        if not is_paths(entry.get(field)):
            return (f'the "{field}" of {name} are not an object of '
                    'path -> sha256')
    for field, form in _ENTRY_FIELDS.items():
        if field in entry and not isinstance(entry[field], form):
            return f'the "{field}" of {name} is not of the type {form.__name__}'
    if 'relies_on' in entry and not _is_text_list(entry['relies_on']):
        return f'the "relies_on" of {name} is not a list of keys'
    return None


def _names_review(review: object) -> bool:
    """Whether a record's ``review`` names a file and its digest."""
    return isinstance(review, dict) and is_path(
        review.get('file')) and is_digest(review.get('sha256'))


def _audit_problem(audit: object) -> str | None:
    """Says why the ``audit`` of a record does not have its form."""
    if not isinstance(audit, dict) or not is_paths(audit.get('proofs')):
        return 'its "audit" has no "proofs" of path -> sha256'
    proved = audit.get('proved')
    if not isinstance(proved, dict) or not all(
            _is_text_list(axioms) for axioms in proved.values()):
        return 'its "audit" has no "proved" of theorem -> axioms'
    return None


def _record_problem(record: dict) -> str | None:
    """Says why a record of ``sealed.lock`` does not have the form of one,
    or returns None. Whether it is valid is ``attestations.problems``'s to
    say."""
    for field in ('kind', 'unit', 'recorded_at',
                  *(('revokes', 'reason') if record.get('kind') == REVOKE else
                    ('origin',))):
        if not isinstance(record.get(field), str):
            return f'its "{field}" is not text'
    if record['kind'] == REVOKE:
        return None
    for field in (*_RECORD_FILES,
                  *(('migrated_from',) if 'migrated_from' in record else ())):
        if not is_paths(record.get(field)):
            return f'its "{field}" is not an object of path -> sha256'
    review = record.get('review')
    if not _names_review(review) or not isinstance(review.get('run_id'), str):
        return 'its "review" names no run, file and sha256'
    return _audit_problem(record['audit']) if 'audit' in record else None


def parse_lock(text: str | bytes) -> Lock:
    """Reads the content of ``sealed.lock`` (module docstring).

    Args:
        text: The file's content.

    Returns:
        The lock.

    Raises:
        ValueError: If the content is not JSON, nests deeper than any lock
            does, is not an object, has a section this module does not know,
            has no ``units``, has ``attestations`` without schema 2 or schema
            2 without them, a section that is not an object of objects, or a
            schema that is not 1 or 2; if a unit entry has no ``files`` of
            path -> sha256, or another field of the wrong type; or if a
            record does not have the form of one: text for ``kind``,
            ``unit`` and ``recorded_at``, and for a ``revoke`` ``revokes``
            and ``reason``, and otherwise ``origin``; path -> sha256 for
            ``content``, ``imports``, ``files`` and ``migrated_from``; a
            ``review`` with a ``run_id``, a ``file`` and its ``sha256``; an
            ``audit``, if it has one, with ``proofs`` of path -> sha256 and
            ``proved`` of theorem -> axioms.
    """
    try:
        raw = json.loads(text)
    except (ValueError, UnicodeDecodeError, RecursionError) as error:
        raise ValueError(f'{SEAL_NAME} is unreadable: {error}') from error
    if not _nests_within(raw, _MAX_DEPTH):
        raise ValueError(f'{SEAL_NAME} is unreadable: it nests deeper than '
                         f'{_MAX_DEPTH} levels')
    if not isinstance(raw, dict):
        raise ValueError(f'{SEAL_NAME} is unreadable: not a JSON object')
    unknown = sorted(set(raw) - _SECTIONS)
    if unknown:
        raise ValueError(f'{SEAL_NAME} is unreadable: unknown sections '
                         f'{unknown}')
    schema = raw.get('schema', 1)
    if (not isinstance(schema, int) or isinstance(schema, bool) or
            schema not in SCHEMAS):
        raise ValueError(f'{SEAL_NAME} is unreadable: the schema is '
                         f'{schema!r}, not one of {SCHEMAS}')
    if 'units' not in raw:
        raise ValueError(f'{SEAL_NAME} is unreadable: it has no "units"')
    if ('attestations' in raw) != (schema == SCHEMA):
        raise ValueError(f'{SEAL_NAME} is unreadable: "attestations" belong to '
                         f'schema {SCHEMA}, and schema {SCHEMA} has them')
    units = _object_of_objects(raw['units'], 'units')
    attestations = _object_of_objects(raw.get('attestations', {}),
                                      'attestations')
    for name, entry in units.items():
        problem = _entry_problem(name, entry)
        if problem:
            raise ValueError(f'{SEAL_NAME} is unreadable: {problem}')
    for key, record in attestations.items():
        problem = _record_problem(record)
        if problem:
            raise ValueError(f'{SEAL_NAME} is unreadable: the record {key}: '
                             f'{problem}')
    return Lock(schema, units, attestations)


def read_lock(root: pathlib.Path) -> Lock:
    """Reads ``sealed.lock``.

    Args:
        root: Repository root.

    Returns:
        The lock; schema 1 with nothing in it if the file does not exist
        (transitional: removed in PR C, with schema 1).

    Raises:
        ValueError: If the file exists but is not a valid seal file
            (``parse_lock``).
    """
    path = root / SEAL_NAME
    if not path.is_file():
        return Lock(1, {}, {})
    try:
        text = path.read_bytes()
    except OSError as error:
        raise ValueError(f'{SEAL_NAME} is unreadable: {error}') from error
    return parse_lock(text)


def write_lock(root: pathlib.Path, found: Lock) -> None:
    """Writes ``sealed.lock``, always in schema 2 with both sections.

    This is the only writer of the file in the core.

    Args:
        root: Repository root.
        found: The lock to write; its schema is ignored.
    """
    (root / SEAL_NAME).write_text(json.dumps(
        {
            'attestations': found.attestations,
            'schema': SCHEMA,
            'units': found.units
        },
        indent=2,
        sort_keys=True) + '\n',
                                  encoding='utf-8')


def read_seals(root: pathlib.Path) -> dict[str, dict]:
    """Reads the sealed units from ``sealed.lock``.

    Args:
        root: Repository root.

    Returns:
        The units by name. Empty if nothing has been sealed.

    Raises:
        ValueError: If ``sealed.lock`` exists but is not a valid seal file.
    """
    return read_lock(root).units


def _sealed(found: Lock) -> dict[str, str]:
    files: dict[str, str] = {}
    for entry in found.units.values():
        files.update(entry['files'])
    return files


def sealed_files(root: pathlib.Path) -> dict[str, str]:
    """Returns the sha256 digest recorded for every sealed file."""
    return _sealed(read_lock(root))


def reviews(found: Lock) -> dict[str, str]:
    """Returns the review file of every entry that names one, with its
    digest; raises ``ValueError`` if a review names no file and digest."""
    files = {}
    for name, entry in sorted(found.units.items()):
        if 'review' not in entry:
            continue
        review = entry['review']
        if not isinstance(review, dict) or not is_path(
                review.get('file')) or not is_digest(review.get('sha256')):
            raise ValueError(f'{SEAL_NAME} is unreadable: the review of {name} '
                             'names no file and digest')
        files[review['file']] = review['sha256']
    return files


def review_files(root: pathlib.Path) -> dict[str, str]:
    """Returns the review file of every seal entry that has a review.

    Returns:
        Each file's path, from the root, with the sha256 digest that the
        entry records.

    Raises:
        ValueError: If ``sealed.lock`` is not a valid seal file, or a review
            names no file or no digest.
    """
    return reviews(read_lock(root))


def _review_paths(found: Lock) -> set[str]:
    """The review file of every entry whose review names one, whether or
    not the review has a digest: what protection keeps of a review that
    ``check`` refuses (``protected_files``)."""
    return {
        entry['review']['file']
        for entry in found.units.values()
        if isinstance(entry.get('review'), dict) and
        is_path(entry['review'].get('file'))
    }


def revoked(found: Lock) -> set[str]:
    """Returns the keys that a ``revoke`` record withdraws."""
    return {
        record.get('revokes') for record in found.attestations.values() if
        record.get('kind') == REVOKE and isinstance(record.get('revokes'), str)
    }


def _attested(record: dict) -> list[dict[str, str]] | None:
    """The bytes that a record attests: the files its material imports, its
    material and its review file, each with its digest; None if the record
    does not name them in the form of a record (``parse_lock``)."""
    review = record.get('review')
    if not is_paths(record.get('imports')) or not is_paths(
            record.get('files')) or not _names_review(review):
        return None
    reviewed = {review['file']: review['sha256']}
    return [record['imports'], record['files'], reviewed]


def record_files(record: object) -> dict[str, str]:
    """Returns the material and the review file of a record, with the
    digests it records: what ``attested_files`` protects of it while it is
    in force. Nothing for a record that does not name them in the form of a
    record (``parse_lock``)."""
    attested = _attested(record) if isinstance(record, dict) else None
    return {} if attested is None else {**attested[1], **attested[2]}


def record_in_force(root: pathlib.Path,
                    found: Lock,
                    key: str,
                    record: dict,
                    frozen: Mapping[str, str] | None = None) -> bool:
    """Whether a record of evidence is in force, by recorded hashes alone.

    A record that is not a ``revoke`` is in force if all of these hold:

    *   no ``revoke`` record names it;
    *   its unit is sealed with exactly the ``files`` of its ``content``, or
        every file of its ``content`` is listed in ``FROZEN`` and locked
        with that digest;
    *   every file of its ``imports`` and of its ``files``, and its review
        file (``review``'s ``file`` and ``sha256``), exists with the digest
        it records: the record attests those bytes and no others.

    Being in force says nothing of whether the record is valid; that is
    ``attestations.problems``'s to say. It is what protection needs.

    Args:
        root: Repository root.
        found: The lock that holds the record.
        key: The record's key.
        record: The record.
        frozen: ``frozen_locked(root)``, if the caller has it.

    Returns:
        Whether the record is in force. A malformed record is not.
    """
    if not isinstance(record, dict) or record.get('kind') == REVOKE or (
            key in revoked(found)):
        return False
    content = record.get('content')
    attested = _attested(record)
    if not is_digests(content) or not content or attested is None:
        return False
    unit = record.get('unit')
    entry = found.units.get(unit) if isinstance(unit, str) else None
    if entry is None or entry.get('files') != content:
        frozen = frozen_locked(root) if frozen is None else frozen
        if any(frozen.get(name) != sha for name, sha in content.items()):
            return False
    return all(
        current_digest(root, name) == sha
        for files in attested
        for name, sha in files.items())


def in_force(root: pathlib.Path, found: Lock) -> dict[str, dict]:
    """Returns the records of a lock that are in force, by key."""
    frozen = frozen_locked(root)
    return {
        key: record
        for key, record in sorted(found.attestations.items())
        if record_in_force(root, found, key, record, frozen)
    }


def attested_files(root: pathlib.Path,
                   found: Lock | None = None) -> dict[str, str]:
    """Returns the material and the review file of every record in force,
    with their digests.

    Args:
        root: Repository root.
        found: The lock, if the caller has read it.

    Returns:
        Each file's path, from the root, with the digest that a record in
        force records: the files of its ``files`` and its review file.

    Raises:
        ValueError: If ``found`` is None and ``sealed.lock`` is not a valid
            seal file.
    """
    found = read_lock(root) if found is None else found
    files: dict[str, str] = {}
    for record in in_force(root, found).values():
        files.update(record_files(record))
    return files


def read_time(text: object) -> datetime.datetime | None:
    """Reads a time with its time zone, as seals and records note it, or
    returns None: one form of ISO 8601 (``_TIME``), read alike on every
    version of Python, as ``datetime.fromisoformat`` is not. A fraction of a
    second of any length is cut to microseconds."""
    found = _TIME.fullmatch(text) if isinstance(text, str) else None
    if found is None:
        return None
    zone = found[8]
    offset = datetime.timedelta(0)
    if zone != 'Z':
        hours, minutes = int(zone[1:3]), int(zone[4:6])
        if hours > 23 or minutes > 59:
            return None
        offset = (-1 if zone[0] == '-' else 1) * datetime.timedelta(
            hours=hours, minutes=minutes)
    fraction = (found[7] or '')[:_MICROSECOND_DIGITS]
    try:
        return datetime.datetime(*(int(part) for part in found.groups()[:6]),
                                 int(fraction.ljust(_MICROSECOND_DIGITS, '0')),
                                 tzinfo=datetime.timezone(offset))
    except ValueError:
        return None


def _moment(text: object) -> datetime.datetime | None:
    """``read_time``, to the second."""
    moment = read_time(text)
    return None if moment is None else moment.replace(microsecond=0)


def _adoptable(record: dict, entry: dict) -> bool:
    """Whether a seal can rest on a record made before it: one whose review
    is its own, not that of an earlier seal of its unit."""
    sealed = entry['review'] if isinstance(entry.get('review'), dict) else {}
    review = record['review']
    return review['file'] != sealed.get('file') or review.get(
        'run_id') == sealed.get('run_id')


def current_records(found: Lock) -> list[tuple[str, dict]]:
    """Lists the records that the current seal of their unit rests on.

    Such a record is not a ``revoke`` and is not revoked, and its unit is
    sealed with exactly the ``files`` of its ``content``. Its
    ``recorded_at`` is not earlier than the seal's ``sealed_at``, both read
    to the second, a time that does not read counting as not earlier; or it
    is the record that the seal adopted, as a seal of the content that a
    valid record in force is about writes no second one (``seal.seal``):
    the latest of its unit and kind whose review is its own
    (``_adoptable``). ``check`` compares the bytes that they attest.

    Args:
        found: The lock.

    Returns:
        ``(key, record)`` pairs, sorted by key; only records that name their
        files and their review file in the form of a record.
    """
    withdrawn = revoked(found)
    eligible = []
    for key, record in sorted(found.attestations.items()):
        if (not isinstance(record, dict) or record.get('kind') == REVOKE or
                key in withdrawn or _attested(record) is None):
            continue
        unit = record.get('unit')
        entry = found.units.get(unit) if isinstance(unit, str) else None
        if entry is None or entry.get('files') != record.get('content'):
            continue
        recorded = _moment(record.get('recorded_at'))
        sealed = _moment(entry.get('sealed_at'))
        since = recorded is None or sealed is None or recorded >= sealed
        if since or _adoptable(record, entry):
            eligible.append((key, record, recorded, since))
    # A record made before the seal counts only if no later one of its unit
    # and kind that the seal may rest on replaced it.
    return [(key, record)
            for key, record, recorded, since in eligible
            if since or not any(other is not None and other > recorded and
                                (item.get('unit'), item.get('kind')) ==
                                (record.get('unit'), record.get('kind'))
                                for _, item, other, _ in eligible)]


def _check_attested(root: pathlib.Path, found: Lock,
                    checked: Mapping[str, str]) -> list[str]:
    """Compares the material and the review file of every record made under
    the current seal of its unit with the digests it records; a file that a
    seal records with the same digest is compared already (``check``)."""
    problems = []
    for key, record in current_records(found):
        for name, sha in sorted(record_files(record).items()):
            if checked.get(name) == sha:
                continue
            now = current_digest(root, name)
            if now is None:
                problems.append(f'{name}: missing (attested by {key})')
            elif now != sha:
                problems.append(f'{name}: MODIFIED (attested by {key})')
    return problems


def _check_frozen(root: pathlib.Path) -> list[str]:
    lock_path = root / LOCK_NAME
    if not lock_path.is_file():
        return [
            f'{LOCK_NAME} is missing: a human runs `python -m '
            'loopgt freeze lock` after reviewing the frozen files'
        ]
    locked = json.loads(lock_path.read_text(encoding='utf-8'))
    current = expand_entries(root, read_entries(root))
    problems = []
    for name in current:
        path = root / name
        if not path.is_file():
            problems.append(f'{name}: missing')
        elif name not in locked:
            problems.append(f'{name}: frozen but not locked')
        elif digest(path) != locked[name]:
            problems.append(f'{name}: MODIFIED')
    for name in sorted(set(locked) - set(current)):
        problems.append(f'{name}: locked but no longer frozen')
    return problems


def _check_files(root: pathlib.Path, expected: Mapping[str, str],
                 label: str) -> list[str]:
    """Compares files with the digests recorded for them."""
    problems = []
    for name in sorted(expected):
        found = current_digest(root, name)
        if found is None:
            problems.append(f'{name}: missing ({label})')
        elif found != expected[name]:
            problems.append(f'{name}: MODIFIED ({label})')
    return problems


def check(root: pathlib.Path) -> list[str]:
    """Compares the protected files with their recorded hashes.

    Args:
        root: Repository root.

    Returns:
        One message per problem. An empty list means the frozen files are
        exactly as a human locked them, the sealed files exactly as they
        were sealed, the review file of every seal exactly as it was when
        the unit was sealed, and the material and the review file of every
        record made under the current seal of its unit exactly as the
        record attests them (``current_records``). A message about such a
        file names the record, ``MODIFIED (attested by <key>)`` or
        ``missing (attested by <key>)``.
    """
    problems = _check_frozen(root)
    try:
        found = read_lock(root)
        reviewed = reviews(found)
    except ValueError as error:
        return problems + [str(error)]
    sealed = _sealed(found)
    return (problems + _check_files(root, sealed, 'sealed') +
            _check_files(root, reviewed, 'review') +
            _check_attested(root, found, {
                **sealed,
                **reviewed
            }))


def protected_files(root: pathlib.Path) -> list[str]:
    """Lists every file a run must leave untouched.

    Args:
        root: Repository root.

    Returns:
        The frozen and sealed files, the review file of every seal, the
        material and the review file of every record in force
        (``attested_files``), and ``FROZEN``, ``frozen.lock`` and
        ``sealed.lock`` themselves, as sorted POSIX paths relative to
        ``root``. A ``sealed.lock`` that does not parse contributes only
        itself, and a seal's review that names no file and digest
        contributes the file it names, if it names one: ``check`` reports
        both, so that no run starts on them, and what can be read of the
        lock stays protected.
    """
    files = set(expand_entries(root, read_entries(root)))
    try:
        found = read_lock(root)
    except ValueError:
        found = None
    if found is not None:
        files.update(_sealed(found))
        files.update(_review_paths(found))
        files.update(attested_files(root, found))
    files.update((LIST_NAME, LOCK_NAME, SEAL_NAME))
    return sorted(files)


def snapshot(root: pathlib.Path) -> dict[str, str | None]:
    """Records the current state of every protected file.

    The caller keeps the result in memory while an agent runs, so the agent
    cannot alter the record it is checked against.

    Args:
        root: Repository root.

    Returns:
        A mapping from path to sha256 digest, or to ``None`` for a
        protected file that does not exist.
    """
    return {
        name: digest(root / name) if (root / name).is_file() else None
        for name in protected_files(root)
    }


def changed_since(root: pathlib.Path, before: dict[str,
                                                   str | None]) -> list[str]:
    """Compares the protected files with an earlier ``snapshot``.

    Args:
        root: Repository root.
        before: The snapshot taken before the run.

    Returns:
        One message per protected file that was modified, deleted or
        created, including files that entered or left the protected set
        because ``FROZEN`` or ``sealed.lock`` changed, or because a record
        went out of force when a file that it attests changed.
    """
    after = snapshot(root)
    problems = []
    for name in sorted(set(before) | set(after)):
        old = before.get(name)
        new = after.get(name)
        if old == new:
            continue
        if name not in after:
            problems.append(f'{name}: no longer protected')
        elif name not in before:
            problems.append(f'{name}: newly protected')
        elif new is None:
            problems.append(f'{name}: deleted')
        elif old is None:
            problems.append(f'{name}: created')
        else:
            problems.append(f'{name}: MODIFIED')
    return problems


@contextlib.contextmanager
def read_only(root: pathlib.Path) -> Iterator[None]:
    """Makes the protected files read-only for the duration of a block.

    This stops accidental edits by any agent, with or without a hook. It is
    not a security boundary: a process running as the same user can change
    the permissions back, which is why ``changed_since`` runs afterwards.

    Args:
        root: Repository root.

    Yields:
        Nothing. The original permissions are restored on exit.
    """
    write_bits = stat.S_IWUSR | stat.S_IWGRP | stat.S_IWOTH
    original = {}
    for name in protected_files(root):
        path = root / name
        if path.is_file():
            original[path] = stat.S_IMODE(path.stat().st_mode)
            path.chmod(original[path] & ~write_bits)
    try:
        yield
    finally:
        for path, mode in original.items():
            if path.is_file():
                path.chmod(mode)


def _git_show(root: pathlib.Path, ref: str, name: str) -> bytes | None:
    """Returns a file's content at a git revision, or None if absent."""
    completed = subprocess.run(['git', 'show', f'{ref}:{name}'],
                               cwd=root,
                               capture_output=True,
                               check=False)
    return completed.stdout if completed.returncode == 0 else None


def _check_seals_against_ref(root: pathlib.Path, ref: str) -> list[str]:
    """Checks that no unit or record of ``ref`` was changed or removed, and
    that the schema did not decrease."""
    at_ref = _git_show(root, ref, SEAL_NAME)
    if at_ref is None:
        return []
    try:
        trusted = parse_lock(at_ref)
        current = read_lock(root)
    except ValueError as error:
        return [f'{SEAL_NAME}: unreadable ({error})']
    problems = [
        f'{SEAL_NAME}: unit "{name}" differs from revision {ref}'
        for name in sorted(trusted.units)
        if current.units.get(name) != trusted.units[name]
    ]
    problems += [
        f'{SEAL_NAME}: attestation "{key}" differs from revision {ref}'
        for key in sorted(trusted.attestations)
        if current.attestations.get(key) != trusted.attestations[key]
    ]
    if current.schema < trusted.schema:
        problems.append(f'{SEAL_NAME}: schema {current.schema} is lower than '
                        f'{trusted.schema} at revision {ref}')
    return problems


def check_against_ref(root: pathlib.Path, ref: str) -> list[str]:
    """Checks the lock files against a trusted git revision.

    ``FROZEN`` and ``frozen.lock`` must be identical to their versions at
    ``ref``. ``sealed.lock`` may have gained units and records, but every
    unit and every record of ``ref`` must be unchanged, and its schema must
    not be lower. Together with ``check`` this proves that the protected
    files are exactly those recorded at ``ref``, even if an agent rewrote a
    lock.

    Args:
        root: Repository root, inside a git work tree.
        ref: A git revision that agents cannot move, for example
            ``origin/main``.

    Returns:
        One message per problem. An empty list means the lock files are
        consistent with ``ref``.
    """
    problems = []
    try:
        for name in (LIST_NAME, LOCK_NAME):
            at_ref = _git_show(root, ref, name)
            path = root / name
            if at_ref is None:
                problems.append(f'{name}: not found at revision {ref}')
            elif not path.is_file():
                problems.append(f'{name}: missing')
            elif path.read_bytes() != at_ref:
                problems.append(f'{name}: differs from revision {ref}')
        problems += _check_seals_against_ref(root, ref)
    except FileNotFoundError:
        return ['git is not installed: cannot compare with a revision']
    return problems
