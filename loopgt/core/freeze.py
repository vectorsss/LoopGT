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
(see ``seal.py``). This module treats sealed files exactly like frozen ones:
``check`` verifies them and a run must not touch them. Seals are
append-only: ``check_against_ref`` accepts new units but no change to a unit
that exists at the trusted revision.
"""

from collections.abc import Iterator
import contextlib
import hashlib
import json
import pathlib
import stat
import subprocess

LIST_NAME = 'FROZEN'
LOCK_NAME = 'frozen.lock'
SEAL_NAME = 'sealed.lock'

_GLOB_CHARS = frozenset('*?[')
_IGNORED_NAMES = frozenset({'.DS_Store'})
_IGNORED_DIRS = frozenset({'__pycache__'})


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


def read_seals(root: pathlib.Path) -> dict[str, dict]:
    """Reads the sealed units from ``sealed.lock``.

    Args:
        root: Repository root.

    Returns:
        The units by name. Empty if nothing has been sealed.

    Raises:
        ValueError: If ``sealed.lock`` exists but is not a valid seal file.
    """
    path = root / SEAL_NAME
    if not path.is_file():
        return {}
    try:
        units = json.loads(path.read_text(encoding='utf-8'))['units']
    except (json.JSONDecodeError, KeyError, TypeError) as error:
        raise ValueError(f'{SEAL_NAME} is unreadable: {error}') from error
    if not isinstance(units, dict):
        raise ValueError(f'{SEAL_NAME} is unreadable: "units" is not an object')
    return units


def sealed_files(root: pathlib.Path) -> dict[str, str]:
    """Returns the sha256 digest recorded for every sealed file."""
    files: dict[str, str] = {}
    for unit in read_seals(root).values():
        files.update(unit.get('files', {}))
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


def _check_sealed(root: pathlib.Path) -> list[str]:
    try:
        expected = sealed_files(root)
    except ValueError as error:
        return [str(error)]
    problems = []
    for name in sorted(expected):
        path = root / name
        if not path.is_file():
            problems.append(f'{name}: missing (sealed)')
        elif digest(path) != expected[name]:
            problems.append(f'{name}: MODIFIED (sealed)')
    return problems


def check(root: pathlib.Path) -> list[str]:
    """Compares the frozen and sealed files with their recorded hashes.

    Args:
        root: Repository root.

    Returns:
        One message per problem. An empty list means the frozen files are
        exactly as a human locked them and the sealed files are exactly as
        they were sealed.
    """
    return _check_frozen(root) + _check_sealed(root)


def protected_files(root: pathlib.Path) -> list[str]:
    """Lists every file a run must leave untouched.

    Args:
        root: Repository root.

    Returns:
        The frozen and sealed files plus ``FROZEN``, ``frozen.lock`` and
        ``sealed.lock`` themselves, as sorted POSIX paths relative to
        ``root``. An unreadable ``sealed.lock`` contributes only itself.
    """
    files = set(expand_entries(root, read_entries(root)))
    try:
        files.update(sealed_files(root))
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
    """Checks that no unit sealed at ``ref`` was changed or removed."""
    at_ref = _git_show(root, ref, SEAL_NAME)
    if at_ref is None:
        return []
    try:
        trusted = json.loads(at_ref)['units']
        current = read_seals(root)
    except (ValueError, KeyError, TypeError) as error:
        return [f'{SEAL_NAME}: unreadable ({error})']
    return [
        f'{SEAL_NAME}: unit "{name}" differs from revision {ref}'
        for name in sorted(trusted)
        if current.get(name) != trusted[name]
    ]


def check_against_ref(root: pathlib.Path, ref: str) -> list[str]:
    """Checks the lock files against a trusted git revision.

    ``FROZEN`` and ``frozen.lock`` must be identical to their versions at
    ``ref``. ``sealed.lock`` may have gained units, but every unit sealed at
    ``ref`` must be unchanged. Together with ``check`` this proves that the
    protected files are exactly those recorded at ``ref``, even if an agent
    rewrote a lock.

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
