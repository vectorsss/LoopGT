"""A temporary git repository for tests of the CI checks."""

import os
import pathlib
import shutil
import subprocess
import tempfile
import unittest

from loopgt.core import freeze

# Variables that take precedence over the identity a test gives git with
# ``-c user.name=...``. A bot run exports them, so a test suite started
# inside one must not hand them to its own git commands.
_IDENTITY_PREFIXES = ('GIT_AUTHOR_', 'GIT_COMMITTER_')


def environment() -> dict[str, str]:
    """Returns this process's environment for a test's own git commands.

    Without git identity variables, and without the settings of the user and
    of the system, such as ``merge.ff``, which would change what a command
    of a test does.
    """
    found = {
        name: value
        for name, value in os.environ.items()
        if not name.startswith(_IDENTITY_PREFIXES)
    }
    found.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM='1')
    return found


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class GitTestCase(unittest.TestCase):
    """A test case with an empty git repository in ``self.root``."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        self.git('init', '-q', '-b', 'main')

    def git(self, *args: str) -> str:
        """Runs git in the repository and returns its standard output."""
        completed = subprocess.run([
            'git', '-c', 'user.name=Test', '-c', 'user.email=test@example.com',
            '-c', 'commit.gpgsign=false', *args
        ],
                                   cwd=self.root,
                                   env=environment(),
                                   check=True,
                                   capture_output=True,
                                   text=True)
        return completed.stdout.strip()

    def write(self, files: dict[str, str | None]) -> None:
        """Writes files; a value of None deletes the file."""
        for name, text in files.items():
            path = self.root / name
            if text is None:
                path.unlink()
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding='utf-8')

    def commit(self, files: dict[str, str | None], message: str = 'c') -> str:
        """Writes files, commits everything and returns the commit hash."""
        self.write(files)
        self.git('add', '-A')
        self.git('commit', '-q', '--allow-empty', '-m', message)
        return self.git('rev-parse', 'HEAD')

    def lock(self) -> None:
        """Records the frozen files' hashes, as a human would."""
        freeze.lock(self.root)
