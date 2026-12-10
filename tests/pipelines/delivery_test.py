"""Tests for loopgt.pipelines.delivery."""

import json
import shutil
import unittest

from loopgt.pipelines import delivery
from tests import fake_repo
from tests import git_fixture

_OPEN_BY_BOT = {
    'url': 'https://github.com/o/r/pull/8',
    'author': {
        'login': 'app/example-bot',
        'is_bot': True
    }
}


class LevelsTest(unittest.TestCase):
    """The delivery levels and branch names."""

    def test_each_level_includes_the_previous_ones(self):
        self.assertTrue(delivery.at_least(delivery.PR, delivery.COMMIT))
        self.assertTrue(delivery.at_least(delivery.PUSH, delivery.PUSH))
        self.assertFalse(delivery.at_least(delivery.COMMIT, delivery.PUSH))
        self.assertFalse(delivery.at_least(delivery.NONE, delivery.COMMIT))

    def test_slug(self):
        self.assertEqual(delivery.slug('pollution_shapley:poa_bound'),
                         'pollution-shapley-poa-bound')


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class RepositoryTest(git_fixture.GitTestCase):
    """Commits, branches and pull requests."""

    def setUp(self):
        super().setUp()
        self.commit({'a/one.txt': '1\n', 'a/two.txt': '2\n', 'b.txt': 'b\n'})
        self.calls = []

        def runner(argv, cwd, env):
            self.calls.append(list(argv))
            return fake_repo.git_runner(argv, cwd, env)

        self.repository = delivery.Repository(self.root, runner)

    def _files(self, commit):
        return self.git('show', '--name-only', '--format=', commit).split()

    def test_commit_takes_only_the_named_paths(self):
        self.write({
            'a/one.txt': '1b\n',
            'a/new.txt': 'n\n',
            'a/two.txt': None,
            'b.txt': 'b2\n'
        })
        commit = self.repository.commit('Change a.', ['a', 'missing'],
                                        exclude=['a/new.txt'])
        self.assertEqual(sorted(self._files(commit)),
                         ['a/one.txt', 'a/two.txt'])
        self.assertEqual(self.git('log', '-1', '--format=%s'), 'Change a.')
        status = self.git('status', '--porcelain').splitlines()
        self.assertEqual(sorted(status), ['?? a/new.txt', 'M b.txt'])

    def test_changed_paths_are_what_is_clean_counts(self):
        self.assertEqual(self.repository.changed_paths(), [])
        self.assertTrue(self.repository.is_clean())
        self.write({
            'a/one.txt': '1b\n',
            'a/two.txt': None,
            'c/d/new.txt': 'n\n',
            'staged.txt': 's\n',
            'ignored.log': 'x\n',
            '.gitignore': '*.log\n',
        })
        self.git('add', 'staged.txt')
        self.assertEqual(self.repository.changed_paths(), [
            '.gitignore', 'a/one.txt', 'a/two.txt', 'c/d/new.txt', 'staged.txt'
        ])
        self.assertFalse(self.repository.is_clean())

    def test_only_an_empty_branch_is_dropped(self):
        self.git('switch', '-q', '-c', 'agent/empty')
        self.assertFalse(
            self.repository.drop_empty_branch('agent/empty', 'agent/empty'))
        self.assertTrue(self.repository.drop_empty_branch(
            'agent/empty', 'main'))
        self.assertEqual(self.repository.branch(), 'main')
        self.git('switch', '-q', '-c', 'agent/full')
        self.commit({'c.txt': 'c\n'})
        self.assertFalse(self.repository.drop_empty_branch(
            'agent/full', 'main'))
        self.assertEqual(self.repository.branch(), 'agent/full')
        self.assertEqual(
            self.git('branch', '--list', '--format', '%(refname:short)',
                     'agent/*').split(), ['agent/full'])

    def test_commit_without_changes_returns_none(self):
        self.assertIsNone(self.repository.commit('Nothing.', ['a']))
        self.assertIsNone(self.repository.commit('Nothing.', ['missing']))

    def test_agent_branch_is_new_on_main_and_kept_otherwise(self):
        self.assertEqual(
            delivery.branch_for_agents(self.repository, 'agent/new'),
            'agent/new')
        # It names the branch and creates none.
        self.assertEqual(self.repository.branch(), 'main')
        self.assertEqual(self.git('branch', '--list', 'agent/*'), '')
        self.repository.switch_new('agent/new')
        self.assertEqual(
            delivery.branch_for_agents(self.repository, 'agent/other'),
            'agent/new')

    def test_agent_branch_needs_a_clean_tree_and_a_known_start(self):
        self.write({'b.txt': 'dirty\n'})
        with self.assertRaisesRegex(delivery.DeliveryError, 'uncommitted'):
            delivery.branch_for_agents(self.repository, 'agent/x')
        self.git('checkout', '--', 'b.txt')
        self.git('switch', '-q', '-c', 'feature')
        with self.assertRaisesRegex(delivery.DeliveryError, 'feature'):
            delivery.branch_for_agents(self.repository, 'agent/x')

    def test_a_paper_is_a_home_and_its_branches_remember_it(self):
        self.assertEqual(self.repository.home(), 'main')
        self.git('switch', '-q', '-c', 'paper/toy-1201-0000')
        self.assertEqual(self.repository.home(), 'paper/toy-1201-0000')
        name = delivery.branch_for_agents(self.repository, 'agent/new')
        self.assertEqual(name, 'agent/new')
        self.repository.switch_new(name)
        self.assertEqual(self.repository.home(), 'paper/toy-1201-0000')
        self.assertEqual(self.git('config', 'branch.agent/new.loopgt-home'),
                         'paper/toy-1201-0000')
        # A branch made from that branch has the same home; one made from
        # main records none.
        self.repository.switch_new('seal/deeper')
        self.assertEqual(self.repository.home(), 'paper/toy-1201-0000')
        self.git('switch', '-q', 'main')
        self.repository.switch_new('agent/from-main')
        self.assertEqual(self.repository.home(), 'main')
        self.assertNotIn('agent/from-main',
                         self.git('config', '--list', '--local'))
        # Deleting a branch deletes its record.
        self.git('switch', '-q', 'main')
        self.git('branch', '-q', '-D', 'agent/new')
        self.assertEqual(self.repository.home('agent/new'), 'main')
        # A record that names no home branch counts as none.
        self.git('config', 'branch.seal/deeper.loopgt-home', 'feature')
        self.assertEqual(self.repository.home('seal/deeper'), 'main')

    def test_a_branch_name_that_is_taken_gets_a_number(self):
        self.git('branch', 'agent/x')
        self.git('branch', 'agent/x-2')
        self.assertEqual(self.repository.free_name('agent/x'), 'agent/x-3')
        self.assertEqual(self.repository.free_name('agent/y'), 'agent/y')
        self.assertEqual(delivery.branch_for_agents(self.repository, 'agent/x'),
                         'agent/x-3')

    def test_pull_request_commands(self):
        self.repository.open_pull_request('paper/x',
                                          'Title',
                                          'Body',
                                          draft=True)
        self.repository.edit_pull_request('paper/x', 'New body')
        self.repository.mark_ready('paper/x')
        self.assertEqual([call for call in self.calls if call[0] == 'gh'], [
            [
                'gh', 'pr', 'list', '--head', 'paper/x', '--state', 'open',
                '--json', 'url,author', '--jq', '.[0] // empty'
            ],
            [
                'gh', 'pr', 'create', '--base', 'main', '--head', 'paper/x',
                '--title', 'Title', '--body', 'Body', '--draft'
            ],
            ['gh', 'pr', 'edit', 'paper/x', '--body', 'New body'],
            ['gh', 'pr', 'ready', 'paper/x'],
        ])

    def test_a_pull_request_that_waits_is_opened_with_the_label(self):
        delivery.publish(self.repository,
                         delivery.PR,
                         'main', ['c1'],
                         'T',
                         'B',
                         hold=True)
        create = [
            call for call in self.calls if call[:3] == ['gh', 'pr', 'create']
        ]
        self.assertEqual(create[0][-2:], ['--label', 'hold'])

    def test_no_label_makes_a_pull_request_merge(self):
        delivery.publish(self.repository, delivery.PR, 'main', ['c1'], 'T', 'B')
        create = [
            call for call in self.calls if call[:3] == ['gh', 'pr', 'create']
        ]
        self.assertNotIn('--label', create[0])

    def test_publish_respects_the_level(self):
        nothing = delivery.publish(self.repository, delivery.COMMIT, 'main',
                                   ['c1'], 'T', 'B')
        self.assertFalse(nothing.pushed)
        self.assertFalse([call for call in self.calls if call[0] == 'gh'])
        pushed = delivery.publish(self.repository, delivery.PUSH, 'main',
                                  ['c1'], 'T', 'B')
        self.assertTrue(pushed.pushed)
        self.assertIsNone(pushed.pull_request)
        opened = delivery.publish(self.repository, delivery.PR, 'main', ['c1'],
                                  'T', 'B')
        self.assertEqual(opened.pull_request, 'https://github.com/o/r/pull/9')
        create = [
            call for call in self.calls if call[:3] == ['gh', 'pr', 'create']
        ]
        self.assertEqual(len(create), 1)
        self.assertIn('--title', create[0])

    def test_open_pull_request_reuses_the_open_one(self):

        def runner(argv, cwd, env):
            del cwd, env  # Unused.
            self.calls.append(list(argv))
            return 0, json.dumps(_OPEN_BY_BOT) + '\n'

        repository = delivery.Repository(self.root, runner)
        self.assertEqual(repository.open_pull_request('agent/x', 'T', 'B'),
                         'https://github.com/o/r/pull/8')
        self.assertEqual(self.calls[0][:3], ['gh', 'pr', 'list'])
        self.assertEqual(len(self.calls), 1)
        self.assertEqual(repository.find_pull_request('agent/x'), _OPEN_BY_BOT)

    def test_every_command_runs_in_the_given_environment(self):
        environments = []

        def runner(argv, cwd, env):
            environments.append(env)
            return fake_repo.git_runner(argv, cwd, env)

        bot = delivery.Repository(self.root, runner, {'PATH': '/x', 'A': '1'})
        bot.push('main')
        self.assertIsNone(bot.find_pull_request('main'))
        self.assertEqual(environments, [{'PATH': '/x', 'A': '1'}] * 2)
        delivery.Repository(self.root, runner).branch()
        self.assertIsNone(environments[-1])

    def test_author_must_be_the_delivering_identity(self):
        by_owner = {'url': 'u', 'author': {'login': 'me', 'is_bot': False}}
        delivery.check_author(None, None)
        delivery.check_author(None, 'example-bot[bot]')
        delivery.check_author(by_owner, None)
        delivery.check_author(_OPEN_BY_BOT, 'example-bot[bot]')
        delivery.check_author(
            {
                'url': 'u',
                'author': {
                    'login': 'example-bot[bot]',
                    'is_bot': True
                }
            }, 'example-bot[bot]')
        with self.assertRaisesRegex(delivery.DeliveryError, 'add --bot'):
            delivery.check_author(_OPEN_BY_BOT, None)
        with self.assertRaisesRegex(delivery.DeliveryError, 'without --bot'):
            delivery.check_author(by_owner, 'example-bot[bot]')
        with self.assertRaisesRegex(delivery.DeliveryError, 'app/example-bot'):
            delivery.check_author(_OPEN_BY_BOT, 'other-bot[bot]')

    def test_failed_command_raises(self):
        with self.assertRaisesRegex(delivery.DeliveryError, 'nope'):
            self.repository.git('switch', 'nope')


if __name__ == '__main__':
    unittest.main()
