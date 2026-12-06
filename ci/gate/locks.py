"""The lock of seals at a revision, read as the core reads it.

``sealed.lock`` (``loopgt.core.freeze``) holds the seals of units and the
records of evidence about them. Every check of the gate that reads it at a
revision reads it here (``lock_rules``, ``protected``, ``stages``), with the
core's strict parse and the core's reader of the reviews that the seals
name (``freeze.reviews``), so that the gate and ``freeze check`` never read
one lock two ways. A lock that does not read is an error, never an empty
lock.

This module imports nothing but ``ci`` and the frozen core, as ``stages``,
which reads the seals for the shapes of stages, does.
"""

import pathlib

from loopgt.core import freeze
from ci import git

_SHORT_HASH = 12


class LockError(ValueError):
    """``sealed.lock`` cannot be read at a revision."""


def review_files(lock: freeze.Lock) -> dict[str, str]:
    """Returns the review file of every seal that names one, with its digest
    (``freeze.reviews``).

    Raises:
        LockError: If a seal's review names no file and digest, which
            ``freeze.check`` reports too.
    """
    try:
        return freeze.reviews(lock)
    except ValueError as error:
        raise LockError(str(error)) from error


def parse(text: str | bytes, where: str = '') -> freeze.Lock:
    """Reads the content of a ``sealed.lock``.

    Args:
        text: The content.
        where: Where it was read, for a message, such as ``at abc123``.

    Returns:
        The lock.

    Raises:
        LockError: If ``freeze.parse_lock`` refuses it, or a seal's review
            names no file and digest.
    """
    try:
        found = freeze.parse_lock(text)
        freeze.reviews(found)
    except ValueError as error:
        raise LockError(f'{error}{f" ({where})" if where else ""}') from error
    return found


def lock_at(root: pathlib.Path, revision: str) -> freeze.Lock:
    """Reads ``sealed.lock`` at a revision.

    Args:
        root: Any directory inside the repository.
        revision: The revision.

    Returns:
        The lock; schema 1 with nothing in it if the revision has none
        (transitional: removed in PR C, with schema 1).

    Raises:
        LockError: If it is not a regular file or does not read (``parse``).
    """
    mode = git.mode(root, revision, freeze.SEAL_NAME)
    if mode is None:
        return freeze.Lock(1, {}, {})
    where = f'at {revision[:_SHORT_HASH]}'
    if mode not in git.REGULAR:
        raise LockError(f'{freeze.SEAL_NAME} is not a regular file {where} '
                        f'(git mode {mode})')
    return parse(git.show(root, revision, freeze.SEAL_NAME) or b'', where)


def sealed_files(lock: freeze.Lock) -> set[str]:
    """Returns the content of every seal and the review file of every seal
    that names one: what a lock protects by itself, without the records."""
    return {name for entry in lock.units.values() for name in entry['files']
           } | set(review_files(lock))
