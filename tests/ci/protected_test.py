"""Tests for ci.gate.protected."""

import contextlib
import io
import json
import unittest
from unittest import mock

from ci.gate import maintainers
from ci.gate import protected
from tests import git_fixture


class PureFunctionsTest(unittest.TestCase):
    """Matching rules that need no repository."""

    def test_parse_frozen_drops_comments_and_blanks(self):
        self.assertEqual(
            protected.parse_frozen('# head\na.py  # why\n\n# b.py\ndir/\n'),
            ['a.py', 'dir/'])

    def test_fixed_paths_are_protected(self):
        for path in ('.github/CODEOWNERS', '.github/workflows/ci.yml',
                     'AGENTS.md', 'agents/roles/prover.md',
                     'ci/gate/protected.py', 'FROZEN', 'frozen.lock',
                     'sealed.lock', 'lakefile.toml', 'lean-toolchain',
                     'lake-manifest.json'):
            self.assertTrue(protected.is_protected(path, [], set()), path)

    def test_ordinary_paths_are_not_protected(self):
        for path in ('README.md', 'agents/prompts/calibration.md',
                     'lean/LoopGT/Domains/DemoNfg/Proofs.lean',
                     'results/x/result.json', 'ci', 'AGENTS.md.bak'):
            self.assertFalse(protected.is_protected(path, [], set()), path)

    def test_frozen_entries_cover_files_directories_and_globs(self):
        entries = ['tool.py', 'spec/', 'domains/*/domain.json']
        self.assertTrue(protected.is_protected('tool.py', entries, set()))
        self.assertTrue(protected.is_protected('spec/a/b.lean', entries, set()))
        self.assertTrue(
            protected.is_protected('domains/x/domain.json', entries, set()))
        self.assertFalse(protected.is_protected('tool.pyc', entries, set()))
        self.assertFalse(protected.is_protected('specs/a', entries, set()))

    def test_sealed_files_are_protected(self):
        self.assertTrue(protected.is_protected('a/b.lean', [], {'a/b.lean'}))

    def test_sealed_paths_reads_units_and_tolerates_garbage(self):
        text = json.dumps(
            {'units': {
                'toy': {
                    'files': {
                        'x.lean': 'aa',
                        'y.json': 'bb'
                    }
                }
            }})
        self.assertEqual(protected.sealed_paths(text), {'x.lean', 'y.json'})
        self.assertEqual(protected.sealed_paths(None), set())
        self.assertEqual(protected.sealed_paths('not json'), set())
        self.assertEqual(protected.sealed_paths('{"units": 3}'), set())


def _main(argv: list[str]) -> int:
    with contextlib.redirect_stdout(io.StringIO()):
        return protected.main(argv)


class CodeownersTest(git_fixture.GitTestCase):
    """Generating and checking .github/CODEOWNERS."""

    def setUp(self):
        super().setUp()
        self.write({
            'FROZEN': 'tool.py\nspec/\ndomains/*/domain.json\n',
            'tool.py': 'X = 1\n',
            'spec/a.lean': '',
            'domains/toy/domain.json': '{}',
        })

    def test_patterns_list_fixed_paths_then_frozen_entries(self):
        patterns = protected.codeowners_patterns(self.root)
        self.assertEqual(patterns[:len(protected.FIXED)],
                         ['/' + path for path in protected.FIXED])
        self.assertEqual(patterns[len(protected.FIXED):],
                         ['/tool.py', '/spec/', '/domains/toy/domain.json'])

    def test_generated_file_passes_the_check(self):
        self.assertEqual(
            _main([
                '--root',
                str(self.root), 'codeowners', '--owners', '@a', '@b'
            ]), 0)
        self.assertEqual(protected.check_codeowners(self.root), [])
        text = (self.root / protected.CODEOWNERS_PATH).read_text()
        self.assertEqual(protected.read_owners(text), ['@a', '@b'])

    def test_the_old_header_passes_until_the_file_is_regenerated(self):
        _main(['--root', str(self.root), 'codeowners', '--owners', '@a'])
        path = self.root / protected.CODEOWNERS_PATH
        new = ('# paths. A pull request under the strict rules may not change '
               'them at all\n# (docs/ci.md).\n')
        old = ('# paths. Agent pull requests may not change them at all '
               '(docs/ci.md).\n')
        text = path.read_text()
        self.assertIn(new, text)
        # The old header also names the old command, before ci/ had groups.
        path.write_text(
            text.replace(new, old).replace('python -m ci.gate.protected',
                                           'python -m ci.protected'))
        self.assertEqual(protected.check_codeowners(self.root), [])
        path.write_text(text.replace(new, '# paths.\n'))
        self.assertIn('out of date', protected.check_codeowners(self.root)[0])
        # The rest of the file is compared under either header.
        path.write_text(text.replace(new, old) + '/extra @a\n')
        self.assertIn('out of date', protected.check_codeowners(self.root)[0])

    def test_new_frozen_entry_makes_the_file_stale(self):
        _main(['--root', str(self.root), 'codeowners', '--owners', '@a'])
        self.write({'FROZEN': 'tool.py\nspec/\nmore.py\n'})
        problems = protected.check_codeowners(self.root)
        self.assertEqual(len(problems), 1)
        self.assertIn('out of date', problems[0])

    def test_missing_file_is_reported(self):
        self.assertEqual(protected.check_codeowners(self.root),
                         ['.github/CODEOWNERS is missing'])

    def test_unsafe_path_is_refused(self):
        self.write({'FROZEN': 'has space.py\n'})
        with self.assertRaises(protected.ProtectedError):
            protected.codeowners_patterns(self.root)


class ChangedProtectedTest(git_fixture.GitTestCase):
    """Protected paths changed between two revisions."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({
            'FROZEN':
                'tool.py\n',
            'tool.py':
                'X = 1\n',
            'other.py':
                'Y = 1\n',
            'sealed.lock':
                json.dumps({'units': {
                    'toy': {
                        'files': {
                            'spec.lean': 'aa'
                        }
                    }
                }}),
            'spec.lean':
                'def a := 1\n',
        })

        patcher = mock.patch.object(maintainers,
                                    'load',
                                    return_value=frozenset({'owner'}))
        patcher.start()
        self.addCleanup(patcher.stop)

    def _changed(self) -> list[str]:
        return protected.changed_protected(self.root, self.base, 'HEAD')

    def test_unprotected_change_is_not_listed(self):
        self.commit({'other.py': 'Y = 2\n'})
        self.assertEqual(self._changed(), [])

    def test_frozen_fixed_and_sealed_changes_are_listed(self):
        self.commit({
            'tool.py': 'X = 2\n',
            'spec.lean': 'def a := 2\n',
            '.github/workflows/ci.yml': 'name: x\n',
        })
        self.assertEqual(self._changed(),
                         ['.github/workflows/ci.yml', 'spec.lean', 'tool.py'])

    def test_unfreezing_and_changing_together_is_still_listed(self):
        self.commit({'FROZEN': '', 'tool.py': 'X = 2\n'})
        self.assertEqual(self._changed(), ['FROZEN', 'tool.py'])

    def _cli(self, branch: str, author: str) -> int:
        return _main([
            '--root',
            str(self.root), 'changed', '--base', self.base, '--head', 'HEAD',
            '--branch', branch, '--author', author
        ])

    def test_cli_fails_everybody_but_maintainers(self):
        self.commit({'tool.py': 'X = 2\n'})
        self.assertEqual(self._cli('fix/x', 'owner'), 0)
        self.assertEqual(self._cli('agent/x', 'owner'), 1)
        for author in ('outsider', 'bot[bot]', ''):
            self.assertEqual(self._cli('fix/x', author), 1, author)

    def test_cli_passes_everybody_without_protected_changes(self):
        self.commit({'other.py': 'Y = 2\n'})
        for author in ('owner', 'outsider', 'bot[bot]'):
            self.assertEqual(self._cli('agent/x', author), 0, author)

    def test_a_pull_request_cannot_name_its_own_author_a_maintainer(self):
        self.commit({
            maintainers.LIST_PATH: 'owner\noutsider\n',
            'tool.py': 'X = 2\n',
        })
        self.assertEqual(self._cli('fix/x', 'outsider'), 1)

    def test_cli_fails_a_maintainer_whose_list_locks_everybody_out(self):
        self.commit({maintainers.LIST_PATH: 'owner\n'})
        self.assertEqual(self._cli('fix/x', 'owner'), 0)
        self.commit({maintainers.LIST_PATH: 'ownr\n'})
        self.assertEqual(self._cli('fix/x', 'owner'), 1)


if __name__ == '__main__':
    unittest.main()
