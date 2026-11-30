"""Tests for bot runs in loopgt.launcher.runner."""

import json
import pathlib
import tempfile
from unittest import mock

from loopgt.bot import github_app
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from tests import fake_repo

_CONFIG = github_app.AppConfig(app_id=42,
                               slug='example-bot',
                               owner='someone',
                               repository='someone/repo',
                               installation_id=7,
                               bot_user_id=99)


class BotRunTest(fake_repo.TestCase):
    """A run with ``bot=True`` against a fake agent."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        outside = tempfile.TemporaryDirectory()
        self.addCleanup(outside.cleanup)
        self.bot_dir = pathlib.Path(outside.name) / 'bot'
        github_app.save_config(self.bot_dir, _CONFIG)
        github_app.save_key(self.bot_dir, 'not a real key')
        self.environ = {
            **fake_repo.ENVIRON, 'LOOPGT_BOT_DIR': str(self.bot_dir),
            'PATH': '/usr/bin:/bin',
            'GH_TOKEN': 'owner-token'
        }
        self.owner_state = {'gh auth status': 'owner'}
        self.seen_env: dict[str, str] = {}

    def _probe(self, environ):
        self.assertEqual(environ.get('GH_TOKEN'), 'owner-token')
        return dict(self.owner_state)

    def _run(self, during=None, bot=True) -> run_record.RunRecord:

        def executor(argv, cwd, env, stdin):
            del argv, cwd, stdin  # Unused.
            self.seen_env.update(env)
            if during is not None:
                during()
            return 0

        return runner.run(self.root,
                          'prover',
                          fake_repo.BACKEND,
                          backends.Settings(),
                          run_record.RunOptions(bot=bot),
                          executor=executor,
                          environ=self.environ,
                          identity_probe=self._probe)

    def test_clean_bot_run_completes_as_the_bot(self):
        record = self._run()
        self.assertEqual(record.status, run_record.COMPLETED)
        self.assertEqual(record.identity, 'example-bot[bot]')
        self.assertEqual(self.seen_env['GIT_AUTHOR_NAME'], 'example-bot[bot]')
        self.assertNotIn('GH_TOKEN', self.seen_env)

    def test_changed_owner_credentials_void_the_run(self):

        def tamper():
            self.owner_state['gh auth status'] = 'someone else'

        record = self._run(during=tamper)
        self.assertEqual(record.status, run_record.VOIDED)
        self.assertEqual(record.identity_violations,
                         ('gh auth status: changed during the run',))

    def test_records_hold_no_secret(self):
        record = self._run()
        run_dir = self.root / 'runs' / record.run_id
        stored = (run_dir / run_record.RECORD_NAME).read_text() + (
            run_dir / run_record.PROMPT_NAME).read_text()
        self.assertNotIn('owner-token', stored)
        self.assertNotIn('not a real key', stored)
        self.assertEqual(
            json.loads(
                (run_dir / run_record.RECORD_NAME).read_text())['identity'],
            'example-bot[bot]')

    def test_run_without_bot_acts_as_the_owner(self):
        record = self._run(bot=False)
        self.assertIsNone(record.identity)
        self.assertNotIn('GIT_CONFIG_GLOBAL', self.seen_env)
        # The owner's token is no exception to the allowlist (agent_env):
        # gh uses the owner's stored login, or the token if it is named.
        self.assertNotIn('GH_TOKEN', self.seen_env)
        self.environ['LOOPGT_PASS_ENV'] = 'GH_TOKEN'
        self._run(bot=False)
        self.assertEqual(self.seen_env['GH_TOKEN'], 'owner-token')

    def test_missing_bot_refuses_the_run(self):
        self.environ['LOOPGT_BOT_DIR'] = str(self.bot_dir.parent / 'nothing')
        with self.assertRaises(run_record.RunRefusedError):
            self._run()

    def test_bot_token_is_requested_with_the_bots_key(self):
        with mock.patch.object(github_app, 'installation_token') as request:
            runner.check_bot_token(self.root, self.environ)
        request.assert_called_once_with(_CONFIG,
                                        self.bot_dir / github_app.KEY_NAME)

    def test_refused_bot_token_refuses_the_bot(self):
        with mock.patch.object(github_app,
                               'installation_token',
                               side_effect=github_app.BotError('HTTP 401')):
            with self.assertRaisesRegex(run_record.RunRefusedError,
                                        'no token was issued: HTTP 401'):
                runner.check_bot_token(self.root, self.environ)

    def test_bot_run_hands_the_bot_down(self):
        self._run()
        self.assertEqual(self.seen_env['LOOPGT_BOT'], '1')
        self.seen_env.clear()
        self._run(bot=False)
        self.assertNotIn('LOOPGT_BOT', self.seen_env)

    def test_nested_run_reuses_the_bot_environment(self):
        parent = self._run()
        inherited = dict(self.seen_env)
        self.seen_env.clear()

        def probe(environ):
            raise AssertionError(f'a nested run probed {environ}')

        child = runner.run(self.root,
                           'reviewer',
                           fake_repo.BACKEND,
                           backends.Settings(),
                           run_record.RunOptions(),
                           executor=lambda argv, cwd, env, stdin: self.seen_env.
                           update(env) or 0,
                           environ=inherited,
                           identity_probe=probe)
        self.assertEqual(child.status, run_record.COMPLETED)
        self.assertEqual(child.identity, 'example-bot[bot]')
        self.assertEqual(child.parent_run, parent.run_id)
        self.assertEqual(self.seen_env['GIT_CONFIG_GLOBAL'],
                         inherited['GIT_CONFIG_GLOBAL'])
        self.assertEqual(self.seen_env['LOOPGT_BOT'], '1')
        self.assertFalse((self.root / 'runs' / child.run_id / 'bot').exists())

    def test_forged_bot_variable_is_refused(self):
        self.environ['LOOPGT_BOT'] = '1'
        with self.assertRaisesRegex(run_record.RunRefusedError,
                                    'GH_TOKEN is set.*GIT_CONFIG_GLOBAL'):
            self._run(bot=False)
        self.assertEqual(list((self.root / 'runs').glob('*/run.json')), [])

    def test_top_level_run_has_no_parent(self):
        self.assertIsNone(self._run().parent_run)

    def test_uninstalled_bot_refuses_the_run(self):
        github_app.save_config(
            self.bot_dir,
            github_app.AppConfig(app_id=42, slug='example-bot',
                                 owner='someone'))
        with self.assertRaisesRegex(run_record.RunRefusedError, 'bot install'):
            self._run()
