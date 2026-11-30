"""Tests for loopgt.bot.identity."""

import json
import pathlib
import tempfile
import unittest

from loopgt.bot import identity


def _gh(accounts: list[dict], code: int = 0):

    def runner(command, environ):
        del command, environ  # Unused.
        return code, json.dumps({'hosts': {'github.com': accounts}}).encode()

    return runner


_ACCOUNT = {
    'host': 'github.com',
    'login': 'owner',
    'active': True,
    'state': 'success',
    'tokenSource': 'keyring',
    'scopes': 'repo',
    'gitProtocol': 'https',
    'token': 'gho_secret',
}


class IdentityTest(unittest.TestCase):
    """Snapshots of the owner's credentials."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.home = pathlib.Path(temp_dir.name)
        self.environ = {'HOME': str(self.home)}

    def _snapshot(self, accounts=(_ACCOUNT,)) -> dict:
        return identity.snapshot(self.environ, _gh(list(accounts)))

    def test_snapshot_keeps_no_token(self):
        state = self._snapshot()
        self.assertNotIn('gho_secret', json.dumps(state))
        self.assertIn('token_sha256', state['gh auth status'])

    def test_unchanged_state_has_no_violation(self):
        self.assertEqual(identity.changed(self._snapshot(), self._snapshot()),
                         [])

    def test_global_git_config_change_is_detected(self):
        before = self._snapshot()
        (self.home / '.gitconfig').write_text('[user]\n\tname = bot\n')
        problems = identity.changed(before, self._snapshot())
        self.assertEqual(len(problems), 1)
        self.assertIn('.gitconfig', problems[0])

    def test_xdg_git_config_is_watched(self):
        before = self._snapshot()
        (self.home / '.config' / 'git').mkdir(parents=True)
        (self.home / '.config' / 'git' / 'config').write_text('x')
        self.assertEqual(len(identity.changed(before, self._snapshot())), 1)

    def test_git_config_global_variable_is_respected(self):
        self.environ['GIT_CONFIG_GLOBAL'] = str(self.home / 'custom')
        self.assertEqual(identity.git_config_files(self.environ),
                         [self.home / 'custom'])

    def test_gh_logout_token_swap_and_scope_change_are_detected(self):
        before = self._snapshot()
        for after in ([], [_ACCOUNT | {
                'token': 'gho_other'
        }], [_ACCOUNT | {
                'scopes': 'repo, admin:org'
        }]):
            self.assertEqual(identity.changed(before, self._snapshot(after)),
                             ['gh auth status: changed during the run'])

    def test_network_state_is_ignored(self):
        self.assertEqual(
            identity.changed(self._snapshot(),
                             self._snapshot([_ACCOUNT | {
                                 'state': 'timeout'
                             }])), [])

    def test_missing_gh_is_reported_as_such(self):

        def missing(command, environ):
            del command, environ  # Unused.
            return 127, b''

        self.assertEqual(
            identity.snapshot(self.environ, missing)['gh auth status'],
            'gh not installed')


if __name__ == '__main__':
    unittest.main()
