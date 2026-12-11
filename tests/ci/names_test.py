"""Tests for ci.gate.names."""

import unittest

from ci.gate import names
from tests import git_fixture


class NamesTest(git_fixture.GitTestCase):
    """What a pull request may call a file that it adds."""

    def setUp(self):
        super().setUp()
        self.base = self.commit(
            {
                'results/core/claim.md': 'A claim.\n',
                'docs/Guide.md': 'A guide.\n'
            }, 'Start.')

    def add(self, *paths: str) -> list[str]:
        """What is said of a commit that adds files, which the file system
        of the test may not be able to hold."""
        blob = self.git('rev-parse', f'{self.base}:docs/Guide.md').strip()
        for path in paths:
            self.git('update-index', '--add', '--cacheinfo',
                     f'100644,{blob},{path}')
        self.git('commit', '-q', '-m', 'Add.')
        found = names.problems(self.root, self.base, 'HEAD')
        self.git('reset', '-q', '--hard', self.base)
        return found

    def test_ordinary_names(self):
        self.assertEqual(
            self.add('results/core/review.md', 'results/core_2/claim.md'), [])
        self.assertEqual(names.problems(self.root, self.base, self.base), [])

    def test_a_name_that_differs_in_case_alone(self):
        self.assertEqual(self.add('results/Core/review.md'), [
            'results/Core/review.md differs from results/core in the case of '
            'its letters alone'
        ])
        self.assertIn('docs/guide.md differs from docs/Guide.md',
                      ' '.join(self.add('docs/guide.md')))
        # Also of two that come together.
        self.assertEqual(len(self.add('a/x.md', 'A/y.md')), 2)

    def test_a_name_that_is_not_ascii(self):
        # A long s, which a Mac reads as an s; two ways to write one letter.
        for path in ('results/core/AGENT\u017f.md', 'docs/e\u0301.md',
                     'docs/\u00e9.md', 'docs/a\x07.md'):
            with self.subTest(path=path):
                found = self.add(path)
                self.assertEqual(len(found), 1, found)
                self.assertIn('is not named in printable ASCII', found[0])
                self.assertTrue(found[0].isascii())

    def test_what_is_there_already_stays(self):
        self.base = self.commit({'docs/caf\u00e9.md': 'Text.\n'}, 'Old.')
        self.assertEqual(self.add('docs/new.md'), [])
        self.commit({'docs/Guide.md': 'A better guide.\n'}, 'Change.')
        self.assertEqual(names.problems(self.root, self.base, 'HEAD'), [])


if __name__ == '__main__':
    unittest.main()
