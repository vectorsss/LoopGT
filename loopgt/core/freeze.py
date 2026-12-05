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
attestations. ``read_lock`` reads both and never fails open: a section it
does not know, a section of the wrong form, or a unit entry without
``files`` of path -> sha256 is an error, never an empty lock.
``write_lock``, the only writer of the file, always writes schema 2.

This module treats sealed files exactly like frozen ones: ``check``
verifies them and a run must not touch them. So it treats the review file
that a seal names, and the files of every record in force
(``record_in_force``), which is decided from recorded hashes alone. Seals
are append-only: ``check_against_ref`` accepts new units and new records
but no change to a unit or a record that exists at the trusted revision,
and no lower schema.
"""

from collections.abc import Iterator, Mapping
import contextlib
import dataclasses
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
# reads.
SCHEMA = 2
SCHEMAS = (1, 2)
# The kind of a record that withdraws another (``attestations``).
REVOKE = 'revoke'

_GLOB_CHARS = frozenset('*?[')
_IGNORED_NAMES = frozenset({'.DS_Store'})
_IGNORED_DIRS = frozenset({'__pycache__'})
_SECTIONS = frozenset({'schema', 'units', 'attestations'})
_SHA256 = re.compile(r'[0-9a-f]{64}')


@dataclasses.dataclass(frozen=True)
class Lock:
    """The content of ``sealed.lock``.

    Attributes:
        schema: 1 for the legacy format, which has no attestations, or 2.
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


def parse_lock(text: str | bytes) -> Lock:
    """Reads the content of ``sealed.lock`` (module docstring).

    Args:
        text: The file's content.

    Returns:
        The lock.

    Raises:
        ValueError: If the content is not JSON, not an object, has a section
            this module does not know, has no ``units``, has ``attestations``
            without schema 2 or schema 2 without them, a section that is not
            an object of objects, a unit entry without ``files`` of
            path -> sha256, or a schema that is not 1 or 2.
    """
    try:
        raw = json.loads(text)
    except (ValueError, UnicodeDecodeError) as error:
        raise ValueError(f'{SEAL_NAME} is unreadable: {error}') from error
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
        if not is_digests(entry.get('files')):
            raise ValueError(f'{SEAL_NAME} is unreadable: the "files" of '
                             f'{name} are not an object of path -> sha256')
    return Lock(schema, units, attestations)


def read_lock(root: pathlib.Path) -> Lock:
    """Reads ``sealed.lock``.

    Args:
        root: Repository root.

    Returns:
        The lock; schema 1 with nothing in it if the file does not exist.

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


def _reviews(found: Lock) -> dict[str, str]:
    """The review file of every entry that names one, with its digest."""
    files = {}
    for name, entry in sorted(found.units.items()):
        if 'review' not in entry:
            continue
        review = entry['review']
        if not isinstance(review, dict) or not isinstance(
                review.get('file'), str) or not is_digest(review.get('sha256')):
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
    return _reviews(read_lock(root))


def revoked(found: Lock) -> set[str]:
    """Returns the keys that a ``revoke`` record withdraws."""
    return {
        record.get('revokes') for record in found.attestations.values() if
        record.get('kind') == REVOKE and isinstance(record.get('revokes'), str)
    }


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
    *   every file of its ``imports`` exists with the digest it records.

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
    if record.get('kind') == REVOKE or key in revoked(found):
        return False
    content = record.get('content')
    imports = record.get('imports')
    if not is_digests(content) or not content or not is_digests(imports):
        return False
    entry = found.units.get(record.get('unit'))
    if entry is None or entry.get('files') != content:
        frozen = frozen_locked(root) if frozen is None else frozen
        if any(frozen.get(name) != sha for name, sha in content.items()):
            return False
    return all(
        current_digest(root, name) == sha for name, sha in imports.items())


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
    """Returns the files of every record in force, with their digests.

    Args:
        root: Repository root.
        found: The lock, if the caller has read it.

    Returns:
        Each file's path, from the root, with the digest a record in force
        records. A record whose ``files`` are malformed protects nothing.

    Raises:
        ValueError: If ``found`` is None and ``sealed.lock`` is not a valid
            seal file.
    """
    found = read_lock(root) if found is None else found
    files: dict[str, str] = {}
    for record in in_force(root, found).values():
        if is_digests(record.get('files')):
            files.update(record['files'])
    return files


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


def _check_attested(root: pathlib.Path, found: Lock) -> list[str]:
    """Compares the files of every record in force with its digests.

    Each record is compared on its own, so that two records in force that
    disagree about a file both show.
    """
    problems = []
    for record in in_force(root, found).values():
        if is_digests(record.get('files')):
            problems += _check_files(root, record['files'], 'attested')
    return sorted(set(problems))


def check(root: pathlib.Path) -> list[str]:
    """Compares the protected files with their recorded hashes.

    Args:
        root: Repository root.

    Returns:
        One message per problem. An empty list means the frozen files are
        exactly as a human locked them, the sealed files exactly as they
        were sealed, the review file of every seal exactly as it was when
        the unit was sealed, and the files of every record in force exactly
        as they were recorded.
    """
    problems = _check_frozen(root)
    try:
        found = read_lock(root)
        reviews = _reviews(found)
    except ValueError as error:
        return problems + [str(error)]
    return (problems + _check_files(root, _sealed(found), 'sealed') +
            _check_files(root, reviews, 'review') +
            _check_attested(root, found))


def protected_files(root: pathlib.Path) -> list[str]:
    """Lists every file a run must leave untouched.

    Args:
        root: Repository root.

    Returns:
        The frozen and sealed files, the review file of every seal, the
        files of every record in force, and ``FROZEN``, ``frozen.lock`` and
        ``sealed.lock`` themselves, as sorted POSIX paths relative to
        ``root``. An unreadable ``sealed.lock`` contributes only itself:
        ``check`` reports it, so that no run starts on it.
    """
    files = set(expand_entries(root, read_entries(root)))
    try:
        found = read_lock(root)
        files.update(_sealed(found))
        files.update(_reviews(found))
        files.update(attested_files(root, found))
    except ValueError:
        pass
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
        created, including files that entered or left the frozen set
        because ``FROZEN`` itself changed.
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
