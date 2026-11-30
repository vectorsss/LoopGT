"""Tests for agent_env: the agent's environment is an allowlist."""

import dataclasses
import pathlib
import tempfile
import unittest

from loopgt.bot import github_app
from loopgt.launcher import agent_env
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from tests import fake_repo

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
# What a launcher's environment may hold that a run does not need.
_OUT = {
    'SSH_AUTH_SOCK': '/tmp/agent.sock',
    'GH_TOKEN': 'gh-token',
    'GITHUB_TOKEN': 'github-token',
    'ANTHROPIC_API_KEY': 'owner-anthropic-key',
    'OPENAI_API_KEY': 'owner-openai-key',
    'GEMINI_API_KEY': 'owner-gemini-key',
    'CLAUDE_CODE_OAUTH_TOKEN': 'claude-token',
    'AWS_SECRET_ACCESS_KEY': 'aws',
    'LOOPGT_API_KEY': 'model-key',
    'LOOPGT_API_KEY_REVIEWER': 'reviewer-key',
    'LOOPGT_PERMISSION_PROVER': 'unrestricted',
    'GIT_CONFIG_GLOBAL': '/owner/gitconfig',
    'PYTHONPATH': '/somewhere',
}
# What a run needs.
_IN = {
    'PATH': '/usr/bin',
    'HOME': '/home/owner',
    'USER': 'owner',
    'LANG': 'en_US.UTF-8',
    'LC_ALL': 'en_US.UTF-8',
    'TERM': 'xterm-256color',
    'TMPDIR': '/tmp/owner',
    'HTTPS_PROXY': 'http://proxy.example:3128',
    'no_proxy': 'localhost',
    'XDG_CONFIG_HOME': '/home/owner/.config',
    'DBUS_SESSION_BUS_ADDRESS': 'unix:path=/run/user/1000/bus',
    'ELAN_HOME': '/home/owner/.elan',
    'LOOPGT_BACKEND_RESEARCHER': 'claude-code',
    'LOOPGT_MODEL': 'm',
    'LOOPGT_EFFORT_SETUP_REVIEWER': 'low',
    'LOOPGT_BASE_URL': 'https://gateway.example',
    'LOOPGT_HEADLESS': '1',
    'LOOPGT_RUN_DIR': 'runs/parent',
    'LOOPGT_ROOT': '/repo',
}


def _bot_environment(environ):
    config = github_app.AppConfig(app_id=1,
                                  slug='loopgt',
                                  owner='owner',
                                  repository='owner/repo',
                                  installation_id=2,
                                  bot_user_id=3)
    return github_app.bot_environment(pathlib.Path('/repo'),
                                      pathlib.Path('/repo/runs/r1'),
                                      pathlib.Path('/bot'), config, environ,
                                      'python3')


class AllowedTest(unittest.TestCase):
    """What ``allowed`` passes on and what it keeps out."""

    def test_only_what_a_run_needs_goes_through(self):
        env, extras = agent_env.allowed({**_IN, **_OUT})
        self.assertEqual(env, _IN)
        self.assertEqual(extras, ())

    def test_the_backends_sign_in_variables_go_through(self):
        environ = {**_IN, 'CODEX_HOME': '/home/owner/.codex', 'OTHER': 'x'}
        env, _ = agent_env.allowed(environ, ('CODEX_HOME',))
        self.assertEqual(env['CODEX_HOME'], '/home/owner/.codex')
        self.assertNotIn('OTHER', env)
        rows = backends.load(_REPO_ROOT)
        self.assertEqual(rows['claude-code'].sign_in_environment,
                         ('CLAUDE_CONFIG_DIR',))
        self.assertEqual(rows['codex'].sign_in_environment, ('CODEX_HOME',))
        self.assertEqual(rows['antigravity'].sign_in_environment,
                         ('AGY_ADC_AUTH', 'GOOGLE_APPLICATION_CREDENTIALS'))

    def test_a_nested_bot_run_keeps_the_bots_variables(self):
        bot = {name: 'set by the parent' for name in github_app.BOT_VARIABLES}
        nested, _ = agent_env.allowed({**_IN, **bot}, nested_bot=True)
        self.assertEqual(nested, {**_IN, **bot})
        outer, _ = agent_env.allowed({**_IN, **bot})
        self.assertEqual(outer, _IN)

    def test_pass_env_names_extra_variables(self):
        environ = {
            **_IN,
            **_OUT, 'LOOPGT_PASS_ENV':
                'SSH_AUTH_SOCK, LOOPGT_API_KEY  NOT_SET,PATH'
        }
        env, extras = agent_env.allowed(environ)
        # PATH is passed anyway, and NOT_SET is not set: neither counts.
        self.assertEqual(extras, ('SSH_AUTH_SOCK', 'LOOPGT_API_KEY'))
        self.assertEqual(env['SSH_AUTH_SOCK'], '/tmp/agent.sock')
        self.assertEqual(env['LOOPGT_PASS_ENV'], environ['LOOPGT_PASS_ENV'])
        self.assertNotIn('GH_TOKEN', env)
        with self.assertRaisesRegex(ValueError, 'not a variable name: A=B'):
            agent_env.extra_names({'LOOPGT_PASS_ENV': 'A=B'})

    def test_the_maintainer_switch_never_reaches_an_agent(self):
        environ = {'PATH': '/bin', 'LOOPGT_MAINTAINER': '1'}
        env, _ = agent_env.allowed(environ)
        self.assertNotIn('LOOPGT_MAINTAINER', env)
        with self.assertRaisesRegex(ValueError, 'never passed'):
            agent_env.allowed({
                **environ, 'LOOPGT_PASS_ENV': 'GH_TOKEN, LOOPGT_MAINTAINER'
            })

    def test_environment_is_not_kept_out_only_when_something_was_passed(self):
        items = ('settings', 'environment')
        self.assertEqual(agent_env.not_kept_out(items, ()), ('settings',))
        self.assertEqual(agent_env.not_kept_out(items, ('X',)), items)

    def test_bot_variables_are_those_a_bot_environment_sets(self):
        env = _bot_environment({})
        self.assertEqual(
            set(env) - {'PATH', github_app.BOT_DIR_ENV},
            set(github_app.BOT_VARIABLES))

    def test_a_bot_run_drops_github_tokens_even_when_they_are_passed(self):
        env, extras = agent_env.allowed({
            **_IN, 'GH_TOKEN': 'gh-token',
            'LOOPGT_PASS_ENV': 'GH_TOKEN'
        })
        self.assertEqual(extras, ('GH_TOKEN',))
        self.assertNotIn('GH_TOKEN', _bot_environment(env))


class AgentEnvironmentTest(unittest.TestCase):
    """The environment ``runner.run`` hands the agent."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        fake_repo.make(self.root)

    def _run(self, backend, settings, environ):
        seen = {}

        def executor(argv, cwd, env, stdin):
            del argv, cwd, stdin  # Unused.
            seen.update(env)
            return 0

        record = runner.run(self.root,
                            'prover',
                            backend,
                            settings,
                            executor=executor,
                            environ=environ)
        return record, seen

    def test_a_key_reaches_the_agent_in_the_backends_own_variable_only(self):
        backend = dataclasses.replace(backends.load(_REPO_ROOT)['claude-code'],
                                      executable='claude-not-run')
        environ = {**_IN, **_OUT}
        record, seen = self._run(
            backend, backends.Settings(api_key=environ['LOOPGT_API_KEY']),
            environ)
        self.assertEqual(seen['ANTHROPIC_API_KEY'], 'model-key')
        for name in _OUT:
            if name != 'ANTHROPIC_API_KEY':
                self.assertNotIn(name, seen)
        self.assertNotIn('model-key', [
            value for name, value in seen.items() if name != 'ANTHROPIC_API_KEY'
        ])
        self.assertNotIn('environment', record.user_config_loaded)
        # Without a key, the owner's own key variable stays out too.
        _, seen = self._run(backend, backends.Settings(), environ)
        self.assertNotIn('ANTHROPIC_API_KEY', seen)

    def test_a_bad_pass_env_refuses_the_run(self):
        backend = backends.load(_REPO_ROOT)['codex']
        with self.assertRaisesRegex(run_record.RunRefusedError,
                                    'LOOPGT_PASS_ENV'):
            self._run(backend, backends.Settings(), {
                **_IN, 'LOOPGT_PASS_ENV': 'GOOD, not-a-name'
            })


if __name__ == '__main__':
    unittest.main()
