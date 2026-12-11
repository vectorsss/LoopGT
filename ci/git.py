"""Read-only git queries for the CI checks.

Every function runs ``git`` in the given repository and changes nothing in
it, but for ``work_tree``, which checks a revision out beside it for as long
as a check reads its files. Paths are exchanged NUL-separated, so unusual
file names cannot be misread.

No command gets the caller's ``GIT_INDEX_FILE``, which git exports to the
hooks of a commit: a query needs no index, and the path it names is wrong
in another work tree. And every comparison of two trees lists submodules
(``--ignore-submodules=none``): a ``.gitmodules`` file, which a pull request
can add, may otherwise tell git to leave one out, and a check would not see
the path change.
"""

from collections.abc import Iterator
import contextlib
import os
import pathlib
import subprocess
import tempfile

# The modes of a regular file in a git tree. Of anything else git stores
# something that the file system does not read at that path: of a symbolic
# link its target, of a submodule a commit.
REGULAR = ('100644', '100755')


class GitError(RuntimeError):
    """A git command failed."""


def _environment() -> dict[str, str]:
    """Returns the environment of a git command (module docstring)."""
    return {
        name: value
        for name, value in os.environ.items()
        if name != 'GIT_INDEX_FILE'
    }


def run(root: pathlib.Path, *args: str, errors: str = 'strict') -> str:
    """Runs a git command and returns its standard output.

    Args:
        root: Any directory inside the repository.
        *args: Arguments after ``git``.
        errors: What to do with output that is not UTF-8, as ``bytes.decode``
            takes it. Paths are decoded strictly; text that a person wrote,
            such as a commit message, with ``replace``.

    Returns:
        The decoded standard output.

    Raises:
        GitError: If git exits with a non-zero status.
    """
    completed = subprocess.run(['git', *args],
                               cwd=root,
                               env=_environment(),
                               capture_output=True,
                               check=False)
    if completed.returncode != 0:
        detail = completed.stderr.decode('utf-8', 'replace').strip()
        raise GitError(f'git {" ".join(args)}: {detail}')
    return completed.stdout.decode('utf-8', errors)


def _split(output: str) -> list[str]:
    return [item for item in output.split('\0') if item]


def show(root: pathlib.Path, revision: str, path: str) -> bytes | None:
    """Returns a file's content at a revision, or None if it is absent."""
    completed = subprocess.run(['git', 'show', f'{revision}:{path}'],
                               cwd=root,
                               env=_environment(),
                               capture_output=True,
                               check=False)
    return completed.stdout if completed.returncode == 0 else None


def mode(root: pathlib.Path, revision: str, path: str) -> str | None:
    """Returns the mode of a path at a revision, or None if it is absent.

    ``REGULAR`` are the modes of a file, ``120000`` is a symbolic link,
    ``160000`` a submodule and ``040000`` a directory. The path is read
    from the top of the repository, letter by letter.
    """
    listed = run(root, '--literal-pathspecs', 'ls-tree', '--full-tree',
                 revision, '--', path).split()
    return listed[0] if listed else None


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


def first_parents(root: pathlib.Path, base: str, head: str) -> list[str]:
    """Lists the commits from ``base`` to ``head`` along first parents.

    These are the commits that were made on the branch itself: a merge
    commit is one of them, and what it merged is not.

    Args:
        root: Any directory inside the repository.
        base: The revision the work started from.
        head: The last revision of the work.

    Returns:
        Full commit hashes, oldest first.
    """
    return run(root, 'rev-list', '--reverse', '--first-parent',
               f'{base}..{head}').split()


def parents(root: pathlib.Path, commit: str) -> list[str]:
    """Returns the parents of a commit, the first one first."""
    return run(root, 'rev-list', '--parents', '-n', '1', commit).split()[1:]


def is_merge(root: pathlib.Path, commit: str) -> bool:
    """Returns whether a commit has more than one parent."""
    return len(parents(root, commit)) > 1


def message(root: pathlib.Path, commit: str) -> str:
    """Returns a commit's message; bytes that are not UTF-8 are replaced."""
    return run(root, 'log', '-1', '--format=%B', commit, errors='replace')


def subject(root: pathlib.Path, commit: str) -> str:
    """Returns a commit's subject as git gives it, read as ``message``.

    That is the first paragraph of the message on one line, which is the
    first line if a blank line follows it.
    """
    return run(root, 'log', '-1', '--format=%s', commit,
               errors='replace').strip()


def author(root: pathlib.Path, commit: str) -> str:
    """Returns the name of a commit's author, as the commit says it.

    Nothing checks that name: it tells a reader who a commit says made it,
    not who did. A rebase keeps it, where it replaces the committer.
    """
    return run(root, 'log', '-1', '--format=%an', commit,
               errors='replace').strip()


def committer(root: pathlib.Path, commit: str) -> str:
    """Returns the name of who committed a commit, as the commit says it.

    As little checked as the author's, and a rebase replaces it by the name
    of whoever rebased.
    """
    return run(root, 'log', '-1', '--format=%cn', commit,
               errors='replace').strip()


def resolve(root: pathlib.Path, revision: str) -> str:
    """Returns the full hash of the commit that a revision names."""
    return run(root, 'rev-parse', '--verify', f'{revision}^{{commit}}').strip()


def tree_of(root: pathlib.Path, revision: str) -> str:
    """Returns the hash of the tree of a revision: equal trees, equal files."""
    return run(root, 'rev-parse', '--verify', f'{revision}^{{tree}}').strip()


def changed_in_commit(root: pathlib.Path, commit: str) -> list[str]:
    """Lists the files a commit changes against its first parent.

    A rename counts as a deletion and an addition, so both paths are listed.
    A merge commit lists nothing; callers that need exact per-commit changes
    must reject merge commits.
    """
    return _split(
        run(root, 'diff-tree', '--no-commit-id', '-r', '--name-only',
            '--no-renames', '--ignore-submodules=none', '--root', '-z', commit))


def changed_between(root: pathlib.Path, base: str, head: str) -> list[str]:
    """Lists the files that differ between two revisions."""
    return _split(
        run(root, 'diff', '--name-only', '--no-renames',
            '--ignore-submodules=none', '-z', base, head))


def changed_modes(root: pathlib.Path, base: str, head: str) -> dict[str, str]:
    """Returns the mode at ``head`` of each file that differs between two
    revisions (``mode``); ``000000`` for a file that ``head`` does not have."""
    fields = _split(
        run(root, 'diff', '--raw', '--no-renames', '--ignore-submodules=none',
            '-z', base, head))
    return {
        path: info.split()[1] for info, path in zip(fields[::2], fields[1::2])
    }


def files_at(root: pathlib.Path, revision: str, prefix: str) -> list[str]:
    """Lists the files under ``prefix`` at a revision; all of them if it is
    empty."""
    return _split(
        run(root, '--literal-pathspecs', 'ls-tree', '--full-tree', '-r',
            '--name-only', '-z', revision, '--', *([prefix] if prefix else [])))


@contextlib.contextmanager
def work_tree(root: pathlib.Path, revision: str) -> Iterator[pathlib.Path]:
    """Checks a revision out into a temporary work tree, then removes it.

    For the checks that read a revision's files from a directory. Nothing in
    the tree is run, and files kept in Git LFS are not fetched. The new tree
    gets an index of its own (module docstring).

    Args:
        root: Any directory inside the repository.
        revision: The revision to check out.

    Yields:
        The directory that holds the revision's files.

    Raises:
        GitError: If git cannot check the revision out.
    """
    environment = {**_environment(), 'GIT_LFS_SKIP_SMUDGE': '1'}
    with tempfile.TemporaryDirectory(prefix='loopgt-tree-') as directory:
        tree = pathlib.Path(directory) / 'tree'
        completed = subprocess.run([
            'git', 'worktree', 'add', '--quiet', '--detach',
            str(tree), revision
        ],
                                   cwd=root,
                                   env=environment,
                                   capture_output=True,
                                   check=False)
        if completed.returncode != 0:
            raise GitError(f'git worktree add {revision}: ' +
                           completed.stderr.decode('utf-8', 'replace').strip())
        try:
            yield tree
        finally:
            subprocess.run(['git', 'worktree', 'remove', '--force',
                            str(tree)],
                           cwd=root,
                           env=environment,
                           capture_output=True,
                           check=False)
