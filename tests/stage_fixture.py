"""The branch of a paper in a temporary repository.

For the tests of how the gate reads the pull request of a paper
(``ci.gate.stages``): a base with one domain, and stages merged into the
paper's branch as the owner would merge them.
"""

import hashlib
import json

from ci.gate import maintainers
from ci.gate import stages
from tests import git_fixture

BRANCH = 'paper/toy-1201-0000'
OWNERS = frozenset({'owner'})
MANIFEST = json.dumps({
    'name': 'toy',
    'title': 'Toy',
    'lean_module': 'LoopGT.Domains.Toy',
    'result_classes': ['bound'],
    'targets': [],
})


def rules(branch: str = BRANCH, author: str = 'owner') -> maintainers.Rules:
    """Returns the rules of a pull request whose maintainers are ``OWNERS``."""
    return maintainers.rules(branch, author, OWNERS)


def lock(**units: str) -> str:
    """Returns a ``sealed.lock`` whose units hold one file each, with the
    digest of a word, as the core's strict parse reads it.

    Args:
        **units: The word of each unit, by its name with ``__`` for ``:``
            and ``_at_`` for ``@``.
    """
    return json.dumps({
        'attestations': {},
        'schema': 2,
        'units': {
            name.replace('__', ':').replace('_at_', '@'): {
                'files': {
                    'x': hashlib.sha256(word.encode()).hexdigest()
                },
                'imports': {}
            } for name, word in units.items()
        }
    }) + '\n'


class BranchTestCase(git_fixture.GitTestCase):
    """The branch of a paper on a base with one domain."""

    def setUp(self):
        super().setUp()
        self.base = self.commit(
            {
                'domains/toy/domain.json': MANIFEST,
                'a.txt': 'a\n'
            }, 'Start.')
        self.git('switch', '-q', '-c', BRANCH)

    def head(self) -> str:
        """Returns the hash of the last commit."""
        return self.git('rev-parse', 'HEAD')

    def stage(self, line: str, *commits: dict) -> tuple[str, str]:
        """Merges a branch of the given commits as a stage.

        Args:
            line: What follows ``LoopGT-Stage:`` in the merge commit.
            *commits: The files of each commit of the stage's branch, as
                ``commit`` takes them.

        Returns:
            The merge commit and the last commit of the stage's branch.
        """
        self.git('switch', '-q', '-c', 'side')
        for number, files in enumerate(commits, 1):
            self.commit(files, f'Work {number}.')
        tip = self.head()
        self.git('switch', '-q', BRANCH)
        self.git('merge', '-q', '--no-ff', 'side', '-m',
                 f'Merge.\n\n{stages.TRAILER}: {line}')
        self.git('branch', '-q', '-D', 'side')
        return self.head(), tip

    def plan(self, given: maintainers.Rules | None = None) -> stages.Plan:
        """Returns how the branch is read, under the owner's rules if none
        are given."""
        return stages.plan(self.root, self.base, 'HEAD', given or rules())

    def problems(self, words: str) -> list[str]:
        """Returns the problems of the branch's plan that hold some words."""
        return [problem for problem in self.plan().problems if words in problem]

    def assert_problem(self, plan: stages.Plan, words: str) -> None:
        """Asserts that a plan has a problem that holds some words."""
        self.assertTrue(any(words in problem for problem in plan.problems),
                        plan.problems)

    def assert_unnamed(self, segment: stages.Segment, base: str) -> None:
        """Asserts that a segment is strict and runs from ``base`` to HEAD."""
        self.assertEqual((segment.kind, segment.base, segment.head),
                         (stages.UNMARKED, base, self.head()))
        self.assertTrue(segment.rules.strict)
