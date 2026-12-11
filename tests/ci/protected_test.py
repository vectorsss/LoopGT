"""Tests for ci.gate.protected."""

import contextlib
import io
import json
import unittest
from unittest import mock

from ci.gate import lock_rules
from ci.gate import maintainers
from ci.gate import protected
from ci import git
from tests import git_fixture
from tests.ci import lock_fixture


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

    def test_what_an_agent_reads_as_instructions_is_protected(self):
        for path in ('CLAUDE.md', 'results/x/CLAUDE.md', 'results/x/claude.MD',
                     'lean/LoopGT/Domains/Toy/Claims/X/AGENTS.md',
                     'results/x/.claude/settings.json', 'results/x/.mcp.json',
                     'docs/x/agents.md', 'results/x/.agent/rules.md',
                     'results/x/copilot-instructions.md'):
            self.assertTrue(protected.is_protected(path, [], set()), path)

    def test_ordinary_paths_are_not_protected(self):
        for path in ('README.md', 'agents/prompts/calibration.md',
                     'lean/LoopGT/Domains/DemoNfg/Proofs.lean',
                     'results/x/result.json', 'ci', 'AGENTS.md.bak',
                     'docs/agents.md', 'agents/claude-code/install.sh',
                     'results/x/claude.md.txt'):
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

    def test_sealed_paths_reads_units_and_their_reviews(self):
        text = json.dumps({
            'attestations': {},
            'schema': 2,
            'units': {
                'toy': {
                    'files': {
                        'x.lean': lock_fixture.digest('x'),
                        'y.json': lock_fixture.digest('y')
                    },
                    'imports': {},
                    'review': {
                        'file': 'r.md',
                        'sha256': lock_fixture.digest('r')
                    }
                }
            }
        })
        self.assertEqual(protected.sealed_paths(text),
                         {'x.lean', 'y.json', 'r.md'})
        self.assertEqual(protected.sealed_paths(None), set())

    def test_a_lock_that_does_not_read_protects_nothing_less(self):
        # The core's strict parse: it fails, never an empty set.
        review = {'file': 'r.md'}
        sections = {'attestations': {}, 'schema': 2}
        units = (3, {
            'toy': {
                'files': {
                    'x': 'aa'
                },
                'imports': {}
            }
        }, {
            'toy': {
                'files': {},
                'imports': {},
                'review': review
            }
        })
        texts = [
            'not json', '[]', '{"attestations": {}, "units": {}}',
            '{"units": {}}',
            json.dumps({
                **sections, 'units': {},
                'more': {}
            })
        ] + [json.dumps({
            **sections, 'units': found
        }) for found in units]
        for text in texts:
            with self.subTest(text=text):
                with self.assertRaises(lock_rules.LockError):
                    protected.sealed_paths(text)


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

    def test_a_new_fixed_path_passes_before_the_file_is_regenerated(self):
        # The check of a pull request runs from its base, whose generator
        # does not know the path yet: the file changes one pull request
        # after the list of fixed paths.
        _main(['--root', str(self.root), 'codeowners', '--owners', '@a'])
        path = self.root / protected.CODEOWNERS_PATH
        text = path.read_text()
        # Without a path in transition the file has every line.
        self.assertEqual(protected.NOT_YET_OWNED, ())
        path.write_text(text.replace('/AGENTS.md', '/OTHER.md'))
        self.assertIn('out of date', protected.check_codeowners(self.root)[0])
        path.write_text(text)
        patcher = mock.patch.object(protected, 'NOT_YET_OWNED',
                                    ('loopgt/__init__.py',))
        patcher.start()
        self.addCleanup(patcher.stop)
        without = text
        for name in protected.NOT_YET_OWNED:
            self.assertIn(name, protected.FIXED)
            (line,) = [
                line for line in text.splitlines(keepends=True)
                if line.split()[:1] == [f'/{name}']
            ]
            without = without.replace(line, '')
        self.assertNotEqual(without, text)
        path.write_text(without)
        self.assertEqual(protected.check_codeowners(self.root), [])
        # No other line may be missing.
        path.write_text(without.replace('/AGENTS.md', '/OTHER.md'))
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
                json.dumps({
                    'attestations': {},
                    'schema': 2,
                    'units': {
                        'toy': {
                            'files': {
                                'spec.lean': lock_fixture.digest('def a := 1\n')
                            },
                            'imports': {}
                        }
                    }
                }),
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

    def test_no_agent_signs_a_result_off_for_a_person(self):

        def signed(name: str | None, status: str = 'candidate') -> tuple:
            """Commits a record; returns whether the check fails for the
            owner, for the owner's agent and for a bot."""
            self.commit({
                'results/better/result.json':
                    json.dumps({
                        'human_signoff': name,
                        'status': status
                    })
            })
            return (self._cli('fix/x', 'owner'), self._cli('agent/x', 'owner'),
                    self._cli('fix/x', 'bot[bot]'))

        self.assertEqual(signed(None), (0, 0, 0))
        self.assertEqual(signed('A Person, 2026-12-11'), (0, 1, 1))
        # One that the base has may stay or go, and not become another's.
        self.base = self.git('rev-parse', 'HEAD').strip()
        self.assertEqual(signed('A Person, 2026-12-11', 'evidence'), (0, 0, 0))
        self.assertEqual(signed(None), (0, 0, 0))
        self.assertEqual(signed('Another'), (0, 1, 1))

    def test_no_agent_adds_a_name_that_may_be_taken_for_another(self):
        blob = self.git('rev-parse', 'HEAD:tool.py').strip()
        self.git('update-index', '--add', '--cacheinfo',
                 f'100644,{blob},docs/Caf\u00e9.md')
        self.git('commit', '-q', '-m', 'Add.')
        self.assertEqual(self._cli('fix/x', 'owner'), 0)
        self.assertEqual(self._cli('agent/x', 'owner'), 1)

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


class ModeTest(git_fixture.GitTestCase):
    """What the checks make of the mode of a file."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({
            'a.txt': 'a\n' * 20,
            'sealed.lock': '{}\n'
        }, 'Start.')

    def test_an_executable_file_is_a_regular_file(self):
        for name in ('tool.sh', 'FROZEN'):
            (self.root / name).write_text('a.txt\n')
            (self.root / name).chmod(0o755)
        self.commit({}, 'Executable files.')
        self.assertEqual(git.mode(self.root, 'HEAD', 'tool.sh'), '100755')
        self.assertEqual(protected.links(self.root, self.base, 'HEAD'), [])
        self.assertEqual(protected.lock_problems(self.root, 'HEAD'), [])

    def test_a_moved_file_beside_a_link(self):
        self.git('mv', 'a.txt', 'b.txt')
        (self.root / 'link').symlink_to('b.txt')
        self.commit({}, 'Move a file and link to it.')
        self.assertEqual(git.changed_modes(self.root, self.base, 'HEAD'), {
            'a.txt': '000000',
            'b.txt': '100644',
            'link': '120000'
        })
        self.assertEqual(protected.links(self.root, self.base, 'HEAD'),
                         ['link'])

    def test_a_deleted_file_is_no_link(self):
        self.commit({'a.txt': None}, 'Delete a file.')
        self.assertEqual(git.changed_modes(self.root, self.base, 'HEAD'),
                         {'a.txt': '000000'})
        self.assertEqual(protected.links(self.root, self.base, 'HEAD'), [])

    def test_a_submodule_is_no_file(self):
        self.git('update-index', '--add', '--cacheinfo',
                 f'160000,{self.base},sub')
        self.git('commit', '-q', '-m', 'A submodule.')
        self.assertEqual(protected.links(self.root, self.base, 'HEAD'), ['sub'])

    def test_every_lock_file_is_a_regular_file(self):
        for name in ('FROZEN', 'frozen.lock'):
            (self.root / name).symlink_to('a.txt')
        self.commit({}, 'Links.')
        self.assertEqual(
            protected.lock_problems(self.root, 'HEAD'),
            ['FROZEN (git mode 120000)', 'frozen.lock (git mode 120000)'])

    def test_a_directory_at_a_lock_is_no_regular_file(self):
        self.git('rm', '-q', 'sealed.lock')
        self.commit({'sealed.lock/x': 'x\n'}, 'A directory.')
        self.assertEqual(protected.lock_problems(self.root, 'HEAD'),
                         ['sealed.lock (git mode 040000)'])


if __name__ == '__main__':
    unittest.main()
