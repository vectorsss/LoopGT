"""What the Lean job reads, and whether a revision changes any of it.

The Lean build and audit of a revision depend only on:

*   the Lean sources and their configuration: ``lean/``, ``lakefile.toml``,
    ``lake-manifest.json`` and ``lean-toolchain``;
*   what the audit reads beside them: ``domains/`` and ``registry/``;
*   the frozen and sealed files, wherever they are, and ``FROZEN``,
    ``frozen.lock`` and ``sealed.lock``: the audit stops if one of them
    changed (``freeze.check``);
*   the job itself, which a pull request brings with it:
    ``.github/workflows/ci.yml`` and ``.github/actions/``.

The checking code, ``loopgt`` and ``ci``, is not among them: in a
pull request it comes from the base revision (``trusted-tools``), so the
pull request's own changes to it do not change what its run does.

The job uses the answer twice (``docs/ci.md``, "What the Lean job does not
repeat"). If nothing differs from the base, the audit of the base cannot
differ from the audit of the revision, so the base is not audited; and a
pull request does not repeat the build and the audit that the run of its
base on ``main`` made and passed.

The frozen and sealed files are listed from the revision's tree. That is
enough when the lock files are equal on both sides, the only case in which
the answer is "nothing differs": a frozen file that was removed is still
named in ``frozen.lock``, and a sealed one in ``sealed.lock``.

Usage::

    python -m ci.lean.lean_inputs --root TREE BASE HEAD

``TREE`` is a work tree of ``HEAD``. Prints what differs; exits 0 if
nothing does, 1 if something does, and 2 if git fails or the tree cannot be
read. The job treats anything but 0 as "something differs".
"""

import argparse
from collections.abc import Sequence
import json
import pathlib
import sys

from loopgt.core import freeze
from ci import git

# Files and directories that the Lean job reads, whatever is frozen.
FIXED = (
    'lean',
    'lakefile.toml',
    'lake-manifest.json',
    'lean-toolchain',
    'domains',
    'registry',
    freeze.LIST_NAME,
    freeze.LOCK_NAME,
    freeze.SEAL_NAME,
    '.github/workflows/ci.yml',
    '.github/actions',
)
# How many differing files ``main`` prints at most.
_SHOWN = 20


def inputs(root: pathlib.Path) -> list[str]:
    """Lists what the Lean job reads in a tree.

    Args:
        root: A work tree of the revision.

    Returns:
        Sorted paths relative to ``root``: the fixed ones, which may be
        directories, and every frozen, locked and sealed file.
    """
    found = set(FIXED)
    found.update(freeze.protected_files(root))
    try:
        found.update(
            json.loads((root / freeze.LOCK_NAME).read_text(encoding='utf-8')))
    except (OSError, ValueError, TypeError):
        pass  # Then frozen.lock differs, or main's own run failed.
    return sorted(found)


def _within(name: str, paths: Sequence[str]) -> bool:
    return any(name == path or name.startswith(f'{path}/') for path in paths)


def differing(root: pathlib.Path, base: str, head: str) -> list[str]:
    """Lists the files the Lean job reads that differ between two revisions.

    Args:
        root: A work tree of ``head``.
        base: The base revision.
        head: The revision under test.

    Returns:
        The differing files, sorted; empty if the job reads the same.

    Raises:
        git.GitError: If git fails, for example on an unknown revision.
    """
    wanted = inputs(root)
    return sorted(name for name in git.changed_between(root, base, head)
                  if _within(name, wanted))


def main(argv: Sequence[str] | None = None) -> int:
    """Prints what differs and returns 0 if nothing does, 1 otherwise."""
    parser = argparse.ArgumentParser(prog='python -m ci.lean.lean_inputs')
    parser.add_argument('--root', required=True, help='a work tree of HEAD')
    parser.add_argument('base')
    parser.add_argument('head')
    args = parser.parse_args(argv)
    try:
        found = differing(pathlib.Path(args.root), args.base, args.head)
    except (git.GitError, OSError, ValueError) as error:
        print(f'error: {error}')
        return 2
    if not found:
        print(f'Nothing the Lean job reads differs from {args.base}.')
        return 0
    print(f'What the Lean job reads differs from {args.base} in '
          f'{len(found)} file(s):')
    for name in found[:_SHOWN]:
        print(f'  {name}')
    if len(found) > _SHOWN:
        print(f'  and {len(found) - _SHOWN} more')
    return 1


if __name__ == '__main__':
    sys.exit(main())
