"""Tests for ci.gate.maintainers."""

import pathlib
import re
import unittest
from unittest import mock

from ci.gate import commit_messages
from ci.gate import maintainers
from ci.gate import protected
from ci.gate import results_index
from ci.gate import review_gate
from tests import git_fixture

_ROOT = pathlib.Path(__file__).resolve().parents[2]
_LOGINS = frozenset({'owner'})


class ParseTest(unittest.TestCase):
    """Reading a list of maintainers."""

    def test_comments_blanks_and_case(self):
        self.assertEqual(
            maintainers.parse('# The list.\n\nOwner\nsecond-one  # why\n'),
            {'owner', 'second-one'})

    def test_a_list_that_names_nobody_is_refused(self):
        for text in ('', '\n\n', '# owner\n'):
            with self.assertRaises(maintainers.MaintainersError):
                maintainers.parse(text)

    def test_what_is_not_a_persons_login_is_refused(self):
        for login in ('example-bot[bot]', '@owner', 'owner, second', '-owner',
                      'owner-', 'a' * 40, 'owner second'):
            with self.assertRaises(maintainers.MaintainersError):
                maintainers.parse(f'owner\n{login}\n')


class LoadTest(git_fixture.GitTestCase):
    """The list the checks read."""

    def test_the_committed_list_is_next_to_the_code(self):
        self.assertEqual(
            maintainers.load(),
            maintainers.parse((_ROOT / maintainers.LIST_PATH).read_text()))

    def test_the_list_does_not_depend_on_the_working_directory(self):
        self.write({maintainers.LIST_PATH: 'intruder\n'})
        before = maintainers.load()
        with mock.patch.object(pathlib.Path, 'cwd', return_value=self.root):
            self.assertEqual(maintainers.load(), before)
        self.assertNotIn('intruder', before)

    def test_an_unreadable_list_fails_closed(self):
        missing = self.root / 'missing.txt'
        with mock.patch.object(maintainers, '_LIST_FILE', missing):
            with self.assertRaises(maintainers.MaintainersError):
                maintainers.load()

    def test_every_check_fails_if_the_list_is_unreadable(self):
        base = self.commit({'a.txt': 'a\n'})
        common = ['--base', base, '--head', 'HEAD', '--author', 'owner']
        root = ['--root', str(self.root)]
        with mock.patch.object(maintainers, '_LIST_FILE', self.root / 'x'):
            for module, argv in ((protected, root + ['changed'] + common),
                                 (commit_messages, root + common),
                                 (review_gate, root + common), (results_index,
                                                                root + common)):
                with mock.patch('builtins.print') as printed:
                    self.assertEqual(module.main(argv), 2, module.__name__)
                self.assertIn('cannot read', printed.call_args.args[0])


class RulesTest(unittest.TestCase):
    """Whose pull request gets which rules."""

    def _strict(self, branch: str, author: str) -> bool:
        return maintainers.rules(branch, author, _LOGINS).strict

    def test_only_a_maintainer_gets_the_owners_rules(self):
        self.assertFalse(self._strict('fix', 'owner'))
        self.assertFalse(self._strict('fix', 'Owner'))
        self.assertFalse(self._strict('seal/x-1124-1824', 'owner'))

    def test_everybody_else_gets_the_strict_rules_on_any_branch(self):
        for author in ('outsider', 'example-bot[bot]', 'owner[bot]', 'owner2',
                       'own', '', ' owner'):
            for branch in ('fix', 'main', 'seal/x', 'owner', 'agent/x', ''):
                self.assertTrue(self._strict(branch, author),
                                f'{author!r} on {branch!r}')

    def test_a_maintainers_agent_branch_gets_the_strict_rules(self):
        self.assertTrue(self._strict('agent/prove-x', 'owner'))
        self.assertFalse(self._strict('fix/agent/x', 'owner'))

    def test_the_reason_is_printed(self):
        for author, branch, words in (
            ('owner', 'fix', 'the owner\'s rules, because its author is a'),
            ('owner', 'agent/x', 'the strict rules, because its branch is an'),
            ('outsider', 'fix',
             'the strict rules, because its author is not a maintainer'),
        ):
            text = str(maintainers.rules(branch, author, _LOGINS))
            self.assertTrue(text.startswith(words), text)
            self.assertIn(f'(branch "{branch}", author "{author}")', text)


class ChangeTest(git_fixture.GitTestCase):
    """A pull request that changes the list."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({maintainers.LIST_PATH: 'owner\n'})

    def _problems(self) -> list[str]:
        return maintainers.change_problems(self.root, self.base, 'HEAD',
                                           _LOGINS)

    def test_an_unchanged_list_is_not_checked(self):
        self.commit({'a.txt': 'a\n'})
        self.assertEqual(self._problems(), [])

    def test_a_base_without_the_list_is_not_checked(self):
        self.base = self.commit({maintainers.LIST_PATH: None})
        self.commit({'a.txt': 'a\n'})
        self.assertEqual(self._problems(), [])

    def test_adding_a_maintainer_passes(self):
        self.commit({maintainers.LIST_PATH: 'owner\nsecond\n'})
        self.assertEqual(self._problems(), [])

    def test_a_list_that_would_lock_everybody_out_is_refused(self):
        for text, words in ((None, 'is missing'), ('# owner\n',
                                                   'names no maintainer'),
                            ('owner\n@second\n', 'is not the GitHub login'),
                            ('ownr\n', 'keeps none of the present')):
            self.commit({maintainers.LIST_PATH: text})
            problems = self._problems()
            self.assertEqual(len(problems), 1, text)
            self.assertIn(words, problems[0])
            self.git('reset', '-q', '--hard', self.base)


class GateWorkflowTest(unittest.TestCase):
    """The gate passes who opened the pull request, and no setting."""

    def test_every_check_gets_the_branch_and_the_author(self):
        text = (_ROOT / '.github/workflows/gate.yml').read_text()
        calls = re.findall(r'python -m ci\.gate\.(\w+) (.+?)(?:\n\n|\n +- |\Z)',
                           text, re.S)
        self.assertEqual(sorted(name for name, _ in calls), [
            'classes', 'commit_messages', 'lean_lint', 'protected',
            'results_index', 'review_gate', 'run_records', 'source_records'
        ])
        for name, arguments in calls:
            self.assertIn('--branch "${BRANCH}"', arguments, name)
            self.assertIn('--author "${AUTHOR}"', arguments, name)
        self.assertNotIn('vars.', text)


if __name__ == '__main__':
    unittest.main()
