"""Names: the paths that a checkout could take for another.

git tells two paths apart by their bytes. A file system may not: that of a
Mac takes ``results/Core`` for ``results/core``, and what Unicode composes
for what it does not. Two such paths in one tree overwrite each other in a
checkout there, so a pull request that adds nothing but new files would
change an old one on the owner's machine. And a letter that only looks like
another hides a name from a check that looks for it.

So what a pull request adds under the strict rules is named in printable
ASCII, and no two paths of its tree differ in the case of their letters
alone (``docs/ci.md``, "Protected files"). ``ci/gate/protected.py`` asks.
"""

from collections.abc import Iterator
import pathlib

from ci import git


def _steps(path: str) -> Iterator[str]:
    """A path and every folder that it lies in, the outermost first."""
    parts = path.split('/')
    for count in range(1, len(parts) + 1):
        yield '/'.join(parts[:count])


def problems(root: pathlib.Path, base: str, head: str) -> list[str]:
    """Lists what a diff adds under a name that may be taken for another.

    Args:
        root: Any directory inside the repository.
        base: The revision the diff starts from.
        head: Its last commit.

    Returns:
        One clause per path, sorted.
    """
    before = set(git.files_at(root, base, ''))
    after = git.files_at(root, head, '')
    added = [path for path in after if path not in before]
    if not added:
        return []
    spelled: dict[str, set[str]] = {}
    for path in after:
        for step in _steps(path):
            spelled.setdefault(step.lower(), set()).add(step)
    found = []
    for path in sorted(added):
        if not path.isascii() or not path.isprintable():
            found.append(f'{path!a} is not named in printable ASCII')
            continue
        twins = set()
        for step in _steps(path):
            twins |= spelled[step.lower()] - {step}
        if twins:
            found.append(f'{path} differs from {", ".join(sorted(twins))} in '
                         'the case of its letters alone')
    return found
