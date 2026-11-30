"""Read-only git queries for the CI checks.

Every function runs ``git`` in the given repository and changes nothing in
it. Paths are exchanged NUL-separated, so unusual file names cannot be
misread.
"""

import pathlib
import subprocess


class GitError(RuntimeError):
    """A git command failed."""


def run(root: pathlib.Path, *args: str) -> str:
    """Runs a git command and returns its standard output.

    Args:
        root: Any directory inside the repository.
        *args: Arguments after ``git``.

    Returns:
        The decoded standard output.

    Raises:
        GitError: If git exits with a non-zero status.
    """
    completed = subprocess.run(['git', *args],
                               cwd=root,
                               capture_output=True,
                               check=False)
    if completed.returncode != 0:
        message = completed.stderr.decode('utf-8', 'replace').strip()
        raise GitError(f'git {" ".join(args)}: {message}')
    return completed.stdout.decode('utf-8')


def _split(output: str) -> list[str]:
    return [item for item in output.split('\0') if item]


def show(root: pathlib.Path, revision: str, path: str) -> bytes | None:
    """Returns a file's content at a revision, or None if it is absent."""
    completed = subprocess.run(['git', 'show', f'{revision}:{path}'],
                               cwd=root,
                               capture_output=True,
                               check=False)
    return completed.stdout if completed.returncode == 0 else None


def merge_base(root: pathlib.Path, first: str, second: str) -> str:
    """Returns the best common ancestor of two revisions."""
    return run(root, 'merge-base', first, second).strip()


def commits(root: pathlib.Path, base: str, head: str) -> list[str]:
    """Lists the commits reachable from ``head`` but not from ``base``.

    Args:
        root: Any directory inside the repository.
        base: The revision the work started from.
        head: The last revision of the work.

    Returns:
        Full commit hashes, oldest first.
    """
    return run(root, 'rev-list', '--reverse', '--topo-order',
               f'{base}..{head}').split()


def is_merge(root: pathlib.Path, commit: str) -> bool:
    """Returns whether a commit has more than one parent."""
    return len(run(root, 'rev-list', '--parents', '-n', '1',
                   commit).split()) > 2


def changed_in_commit(root: pathlib.Path, commit: str) -> list[str]:
    """Lists the files a commit changes against its first parent.

    A rename counts as a deletion and an addition, so both paths are listed.
    A merge commit lists nothing; callers that need exact per-commit changes
    must reject merge commits.
    """
    return _split(
        run(root, 'diff-tree', '--no-commit-id', '-r', '--name-only',
            '--no-renames', '--root', '-z', commit))


def changed_between(root: pathlib.Path, base: str, head: str) -> list[str]:
    """Lists the files that differ between two revisions."""
    return _split(
        run(root, 'diff', '--name-only', '--no-renames', '-z', base, head))


def files_at(root: pathlib.Path, revision: str, prefix: str) -> list[str]:
    """Lists the files under ``prefix`` at a revision."""
    return _split(
        run(root, 'ls-tree', '-r', '--name-only', '-z', revision, '--', prefix))
