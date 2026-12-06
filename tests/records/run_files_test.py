"""Tests for loopgt.records.run_files."""

import json
import pathlib
import tempfile
import unittest

from loopgt.records import run_files

_RUN = '20261202T100000Z-researcher-claude-code-1a2b'
_UNIT = 'results/better_bound'


class LocateTest(unittest.TestCase):
    """Where a published file is."""

    def test_a_published_file(self):
        found = run_files.locate(f'{_UNIT}/runs/{_RUN}/prompt.md')
        self.assertEqual(
            (found.unit_dir, found.run_id, found.name, found.problem),
            (_UNIT, _RUN, 'prompt.md', ''))
        self.assertEqual(
            run_files.locate(f'domains/toy/runs/{_RUN}/run.json').unit_dir,
            'domains/toy')

    def test_paths_that_are_no_published_files(self):
        self.assertIsNone(run_files.locate(f'{_UNIT}/runs.json'))
        self.assertIsNone(run_files.locate(f'runs/{_RUN}/run.json'))
        self.assertIsNone(run_files.locate(f'lean/runs/{_RUN}/run.json'))
        for path, words in (
            (f'{_UNIT}/runs/notes.md', 'a directory per run'),
            (f'{_UNIT}/runs/x/run.json', 'a directory per run'),
            (f'{_UNIT}/runs/{_RUN}/scratch/a.py', 'a directory per run'),
            (f'{_UNIT}/runs/{_RUN}/paper.pdf', 'publishes only'),
        ):
            with self.subTest(path=path):
                self.assertIn(words, run_files.locate(path).problem)


class SanitizeTest(unittest.TestCase):
    """What leaves a text before it is published."""

    def setUp(self):
        self.root = pathlib.Path('/Users/someone/Code/LoopGT')

    def _clean(self, text, environ=None):
        return run_files.sanitize(text, self.root, environ or {})

    def test_paths_of_the_machine(self):
        self.assertEqual(self._clean(f'{self.root}/lean/A.lean'),
                         './lean/A.lean')
        self.assertEqual(self._clean('/home/runner/work/x'), '~/work/x')
        self.assertEqual(self._clean('/Users/other/notes'), '~/notes')
        self.assertEqual(
            self._clean('/private/tmp/claude-501/-Users-someone-Code-LoopGT/a'),
            '/private/tmp/claude-501/-~-Code-LoopGT/a')

    def test_paths_of_throwaway_work_trees(self):
        tree = '/private/var/folders/ab/T/loopgt-tree-k2j_3h4/tree'
        self.assertEqual(self._clean(f'Built {tree}/lean/A.lean and "{tree}".'),
                         'Built ./lean/A.lean and ".".')
        self.assertEqual(self._clean('/tmp/loopgt-tree-ab/trees/x'),
                         '/tmp/loopgt-tree-ab/trees/x')

    def test_credentials(self):
        for secret in ('ghs_' + 'a' * 36, 'github_pat_' + 'b' * 40,
                       'sk-ant-' + 'c' * 40, 'AKIA' + 'D' * 16,
                       '-----BEGIN RSA PRIVATE KEY-----'):
            with self.subTest(secret=secret[:8]):
                self.assertEqual(self._clean(f'key {secret} end'),
                                 f'key {run_files.REDACTED} end')

    def test_values_of_secret_variables(self):
        environ = {'LOOPGT_API_KEY': 'not-a-pattern-12345', 'HOME': '/x'}
        self.assertEqual(self._clean('use not-a-pattern-12345 now', environ),
                         f'use {run_files.REDACTED} now')
        # A short value or a variable not named like a secret stays.
        self.assertEqual(self._clean('x', {'TOKEN': 'x'}), 'x')

    def test_a_long_text_keeps_its_beginning_and_end(self):
        text = 'a' * run_files.MAX_BYTES + 'b' * 100
        clean = self._clean(text)
        self.assertLessEqual(len(clean.encode()), run_files.MAX_BYTES)
        self.assertTrue(clean.startswith('aaa'))
        self.assertTrue(clean.endswith('b' * 100))
        self.assertIn('bytes left out', clean)


class PublishTest(unittest.TestCase):
    """Copying the three files of a run into its unit."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()  # pylint: disable=consider-using-with
        self.addCleanup(temp.cleanup)
        self.root = pathlib.Path(temp.name)
        self.run_dir = self.root / 'runs' / _RUN
        self.run_dir.mkdir(parents=True)
        (self.run_dir / 'run.json').write_text(
            json.dumps({
                'run_id': _RUN,
                'role': 'researcher',
                'endpoint': 'private.example',
                'identity_violations': ['GH_TOKEN'],
                'stopped_because': f'{self.root}/notes said so',
            }))
        (self.run_dir / 'prompt.md').write_text(f'Work in {self.root}/lean.\n')
        (self.run_dir / 'paper.pdf').write_bytes(b'%PDF')

    def test_publishes_the_three_files_and_nothing_else(self):
        written = run_files.publish(self.root, _UNIT, _RUN, {})
        self.assertEqual(
            written,
            [f'{_UNIT}/runs/{_RUN}/run.json', f'{_UNIT}/runs/{_RUN}/prompt.md'])
        record = json.loads((self.root / written[0]).read_text())
        self.assertEqual(list(record), list(run_files.PUBLISHED_KEYS))
        self.assertNotIn('endpoint', record)
        self.assertEqual(record['stopped_because'], './notes said so')
        self.assertEqual((self.root / written[1]).read_text(),
                         'Work in ./lean.\n')
        for path in written:
            self.assertEqual(
                run_files.problems(path, (self.root / path).read_bytes()), [])

    def test_a_published_file_never_changes(self):
        run_files.publish(self.root, _UNIT, _RUN, {})
        (self.run_dir / 'prompt.md').write_text('Another prompt.\n')
        self.assertEqual(run_files.publish(self.root, _UNIT, _RUN, {}), [])
        self.assertEqual(
            (self.root / _UNIT / 'runs' / _RUN / 'prompt.md').read_text(),
            'Work in ./lean.\n')

    def test_a_record_of_another_run_is_not_published(self):
        (self.run_dir / 'run.json').write_text(json.dumps({'run_id': 'x'}))
        self.assertEqual(run_files.publish(self.root, _UNIT, _RUN, {}),
                         [f'{_UNIT}/runs/{_RUN}/prompt.md'])

    def test_the_tree_check_finds_runs_without_an_entry(self):
        run_files.publish(self.root, _UNIT, _RUN, {})
        self.assertEqual(run_files.tree_problems(self.root, {_UNIT: {_RUN}}),
                         [])
        self.assertEqual(run_files.tree_problems(self.root, {}), [
            f'{_UNIT}/runs/{_RUN}: {_UNIT}/runs.json has no entry for this run'
        ])
        self.assertEqual(run_files.published(self.root, _UNIT),
                         {_RUN: ['prompt.md', 'run.json']})


if __name__ == '__main__':
    unittest.main()
