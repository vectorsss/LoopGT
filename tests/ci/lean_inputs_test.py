"""Tests for ci.lean.lean_inputs: what the Lean job reads, and what differs."""

import contextlib
import io
import json
import unittest

from ci.lean import lean_inputs
from tests import git_fixture
from tests.ci import lock_fixture

# One sealed unit, whose file lies outside what the job reads anyway.
_SEALS = json.dumps({
    'attestations': {},
    'schema': 2,
    'units': {
        'toy': {
            'files': {
                'sealed.txt': lock_fixture.digest('sealed\n')
            },
            'imports': {}
        }
    }
})


class DifferingTest(git_fixture.GitTestCase):
    """Which changed files the Lean job reads."""

    def setUp(self):
        super().setUp()
        self.write({
            'FROZEN': 'tool.py\nspec/\n',
            'tool.py': 'X = 1\n',
            'spec/a.md': 'a\n',
            'spec/b.md': 'b\n',
            'sealed.lock': _SEALS,
            'sealed.txt': 'sealed\n',
            'lean/A.lean': 'def a := 1\n',
            'docs/a.md': 'a\n',
        })
        self.lock()
        self.base = self.commit({})

    def _differing(self, files: dict[str, str | None]) -> list[str]:
        head = self.commit(files)
        return lean_inputs.differing(self.root, self.base, head)

    def test_nothing_the_job_reads(self):
        self.assertEqual(
            self._differing({
                'docs/a.md': 'changed\n',
                'loopgt/cli.py': 'Y = 2\n',
                'ci/gate.py': '',
                'tests/x_test.py': '',
                '.github/workflows/gate.yml': '',
                'leanish.md': '',
                'domains.md': '',
            }), [])

    def test_fixed_inputs(self):
        files = {
            'lean/A.lean': 'def a := 2\n',
            'lakefile.toml': '',
            'lake-manifest.json': '{}',
            'lean-toolchain': 'v1\n',
            'domains/toy/domain.json': '{}',
            'registry/literature_axioms.json': '[]',
            '.github/workflows/ci.yml': '',
            '.github/actions/install-elan/action.yml': '',
        }
        self.assertEqual(self._differing(files), sorted(files))

    def test_the_records_of_the_results(self):
        # The audit gate reads the status of a result, so a changed record
        # changes its answer; nothing else under results/ does.
        record = 'results/better_bound/result.json'
        self.assertEqual(
            self._differing({
                record: '{}\n',
                'results/better_bound/review.md': 'x\n',
                'results/README.md': 'x\n',
                'results/result.json': '{}\n',
                'results/better_bound/more/result.json': '{}\n',
            }), [record])
        self.base = self.git('rev-parse', 'HEAD')
        self.assertEqual(self._differing({record: '{"status": "verified"}\n'}),
                         [record])
        self.base = self.git('rev-parse', 'HEAD')
        self.assertEqual(self._differing({record: None}), [record])

    def test_a_frozen_file_outside_the_fixed_inputs(self):
        self.assertEqual(self._differing({'tool.py': 'X = 2\n'}), ['tool.py'])

    def test_a_new_file_in_a_frozen_directory(self):
        self.assertEqual(self._differing({'spec/c.md': 'c\n'}), ['spec/c.md'])

    def test_a_removed_frozen_file_named_only_in_the_lock(self):
        self.assertEqual(self._differing({'spec/b.md': None}), ['spec/b.md'])

    def test_a_sealed_file_outside_the_fixed_inputs(self):
        self.assertEqual(self._differing({'sealed.txt': 'changed\n'}),
                         ['sealed.txt'])

    def test_the_lists_and_the_locks(self):
        self.assertEqual(
            self._differing({
                'FROZEN': 'tool.py\n',
                'frozen.lock': '{}',
                'sealed.lock': '{"attestations": {}, "schema": 2, "units": {}}',
            }), ['FROZEN', 'frozen.lock', 'sealed.lock'])


class MainTest(git_fixture.GitTestCase):
    """The exit status and the output of the command."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({'FROZEN': '\n', 'docs/a.md': 'a\n'})

    def _main(self, *argv: str) -> tuple[int, str]:
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            code = lean_inputs.main(['--root', str(self.root), *argv])
        return code, output.getvalue()

    def test_nothing_differs(self):
        head = self.commit({'docs/a.md': 'b\n'})
        code, output = self._main(self.base, head)
        self.assertEqual(code, 0)
        self.assertIn('Nothing the Lean job reads differs', output)

    def test_something_differs(self):
        head = self.commit({'lean/A.lean': '', 'docs/a.md': 'b\n'})
        code, output = self._main(self.base, head)
        self.assertEqual(code, 1)
        self.assertIn('  lean/A.lean', output)
        self.assertNotIn('docs/a.md', output)

    def test_many_files_are_cut_short(self):
        head = self.commit({f'lean/{i:02}.lean': '' for i in range(25)})
        code, output = self._main(self.base, head)
        self.assertEqual(code, 1)
        self.assertIn('in 25 file(s)', output)
        self.assertIn('and 5 more', output)
        self.assertNotIn('lean/24.lean', output)

    def test_an_unknown_revision_is_an_error(self):
        code, output = self._main('0' * 40, 'HEAD')
        self.assertEqual(code, 2)
        self.assertIn('error: git diff', output)


if __name__ == '__main__':
    unittest.main()
