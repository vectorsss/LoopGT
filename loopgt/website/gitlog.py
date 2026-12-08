"""Read-only git queries for the site.

Every date of the site comes from here or from a record that git holds, never
from the clock, so that the same commit gives the same bytes.
"""

from collections.abc import Iterator, Sequence
import dataclasses
import datetime
import pathlib
import subprocess

_MARK = '\x01'
_FIELD = '\x02'
_FORMAT = f'{_MARK}%H{_FIELD}%at{_FIELD}%s'


class GitError(RuntimeError):
    """A git command failed, or the history is not there."""


@dataclasses.dataclass(frozen=True)
class Commit:
    """A commit.

    Attributes:
        hash: Its full hash.
        when: Its author date in UTC, ``YYYY-MM-DDTHH:MM:SSZ``. A rebase
            changes the other date, the committer's.
        paths: The files it changes, among those asked for.
    """
    hash: str
    when: str
    paths: tuple[str, ...] = ()


def stamp(seconds: int) -> str:
    """Returns a time in seconds since 1970 as ``YYYY-MM-DDTHH:MM:SSZ``."""
    moment = datetime.datetime.fromtimestamp(seconds, datetime.timezone.utc)
    return moment.strftime('%Y-%m-%dT%H:%M:%SZ')


class Repository:
    """The history of a repository. Use it in a ``with`` statement.

    Args:
        root: The repository root.
    """

    def __init__(self, root: pathlib.Path):
        self._root = root
        self._blobs: subprocess.Popen | None = None

    def __enter__(self) -> 'Repository':
        return self

    def __exit__(self, *_) -> None:
        if self._blobs is not None:
            self._blobs.stdin.close()
            self._blobs.stdout.close()
            self._blobs.wait()
            self._blobs = None

    def _run(self, *args: str) -> str:
        try:
            completed = subprocess.run(
                ['git', '-c', 'core.quotePath=false', *args],
                cwd=self._root,
                capture_output=True,
                check=False)
        except FileNotFoundError as error:
            raise GitError('git is not installed') from error
        if completed.returncode != 0:
            message = completed.stderr.decode('utf-8', 'replace').strip()
            raise GitError(f'git {" ".join(args)}: {message}')
        return completed.stdout.decode('utf-8', 'replace')

    def head(self) -> Commit:
        """Returns the commit that the work tree is at."""
        commit, seconds = self._run('log', '-1', '--format=%H %at').split()
        return Commit(commit, stamp(int(seconds)))

    def positions(self) -> dict[str, int]:
        """Returns where each commit of HEAD's history stands, oldest at 0.

        A parent always stands before its children, so commits whose dates are
        the same second keep the order in which they were made.
        """
        commits = self._run('rev-list', '--topo-order', '--reverse',
                            'HEAD').split()
        return {commit: number for number, commit in enumerate(commits)}

    def is_shallow(self) -> bool:
        """Whether the history was cut off when the repository was cloned."""
        return self._run('rev-parse',
                         '--is-shallow-repository').strip() == 'true'

    def is_changed(self, paths: Sequence[str]) -> bool:
        """Whether the work tree differs from HEAD at some path."""
        return bool(
            self._run('status', '--porcelain', '--untracked-files=all', '--',
                      *paths).strip())

    def commits(self,
                paths: Sequence[str],
                first_parent: bool = False) -> list[Commit]:
        """Lists the commits that change some path, oldest first.

        Args:
            paths: Pathspecs.
            first_parent: Whether to follow the first parents only. A merge
                then stands for everything it brought. Otherwise merges are
                left out.

        Returns:
            The commits, a parent always before its children.
        """
        kind = (('--first-parent', '-m') if first_parent else
                ('--no-merges', '--topo-order'))
        output = self._run('log', '--reverse', *kind, '--name-only',
                           '--no-renames', f'--format={_FORMAT}', '--', *paths)
        found = []
        for block in output.split(_MARK)[1:]:
            head, *names = block.split('\n')
            commit, seconds, _ = head.split(_FIELD, 2)
            found.append(
                Commit(commit, stamp(int(seconds)),
                       tuple(name for name in names if name)))
        return found

    def first_author(self, path: str) -> str:
        """Returns the author's name of the commit that added a file.

        Args:
            path: The file, from the root.

        Returns:
            The name, or '' if the history does not add the file.
        """
        names = self._run('log', '--reverse', '--diff-filter=A', '--format=%an',
                          '--', path).splitlines()
        return names[0].strip() if names else ''

    def last_change(self, path: str) -> str:
        """Returns when the last commit that changed a file was written, in
        the form of ``stamp``, or '' if the history does not change it."""
        found = self._run('log', '-1', '--no-merges', '--format=%at', '--',
                          path).strip()
        return stamp(int(found)) if found else ''

    def versions(self, path: str) -> Iterator[tuple[str, str]]:
        """Yields the texts that a file had along the first parents of HEAD,
        newest first, each with when the commit that wrote it was made. A
        merge stands for what it brought; a commit that removes the file
        yields nothing."""
        for commit in reversed(self.commits([path], first_parent=True)):
            content = self.show(commit.hash, path)
            if content is not None:
                yield commit.when, content

    def show(self, revision: str, path: str) -> str | None:
        """Returns a file's text at a revision, or None if it is absent."""
        if self._blobs is None:
            # pylint: disable-next=consider-using-with
            self._blobs = subprocess.Popen(['git', 'cat-file', '--batch'],
                                           cwd=self._root,
                                           stdin=subprocess.PIPE,
                                           stdout=subprocess.PIPE)
        self._blobs.stdin.write(f'{revision}:{path}\n'.encode())
        self._blobs.stdin.flush()
        header = self._blobs.stdout.readline().decode('utf-8', 'replace')
        if not header.rstrip().endswith(('missing', 'ambiguous')):
            size = int(header.split()[-1])
            content = self._blobs.stdout.read(size + 1)[:-1]
            if header.split()[1] == 'blob':
                return content.decode('utf-8', 'replace')
        return None
