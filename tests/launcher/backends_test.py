"""Tests for loopgt.launcher.backends.

The shipped adapter table too.
"""

import json
import pathlib
import tempfile
import unittest

from loopgt.launcher import backends
from loopgt.launcher import command_line

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
_KEY = 'sk-secret-123'
_LINE = 'Read the file runs/r1/prompt.md.'
_HOME = '/home/someone'
# What every run of the shipped rows gets, before the rules that differ.
_CLAUDE_EXCLUDES = json.dumps({
    'claudeMdExcludes': [
        f'{_HOME}/.claude/CLAUDE.md', f'{_HOME}/.claude/rules/**',
        '**/CLAUDE.local.md'
    ]
})
_CLAUDE_FIXED = ('--setting-sources', 'project', '--strict-mcp-config',
                 '--effort', 'high')
_CODEX_FIXED = [
    'model_reasoning_effort="high"', 'allow_login_shell=false',
    'features.plugins=false', 'features.apps=false', 'features.memories=false',
    'features.hooks=false'
]
# A rule that passes the effort without changing the command line.
_EFFORT_RULE = {'when': 'always', 'environment': {'AGENT_EFFORT': '{effort}'}}


def _settings_argument(argv: tuple[str, ...]) -> dict:
    """Returns the JSON object that follows ``--settings`` in argv."""
    return json.loads(argv[argv.index('--settings') + 1])


def _overrides(argv: tuple[str, ...]) -> list[str]:
    """Returns the values that follow each ``--config`` in argv."""
    return [argv[i + 1] for i, item in enumerate(argv) if item == '--config']


class SettingsTest(unittest.TestCase):
    """Reading the agent-neutral environment variables."""

    def test_settings_from_environ_reads_global_values(self):
        settings = backends.settings_from_environ(
            {
                'LOOPGT_BACKEND': 'codex',
                'LOOPGT_MODEL': 'm1',
                'LOOPGT_BASE_URL': 'https://api.example.com/v1',
                'LOOPGT_API_KEY': _KEY,
                'LOOPGT_PROTOCOL': 'openai-responses',
            },
            role='prover')
        self.assertEqual(
            settings,
            backends.Settings(backend='codex',
                              model='m1',
                              base_url='https://api.example.com/v1',
                              api_key=_KEY,
                              protocol='openai-responses',
                              auth='x-api-key'))

    def test_settings_from_environ_prefers_role_overrides(self):
        settings = backends.settings_from_environ(
            {
                'LOOPGT_BACKEND': 'codex',
                'LOOPGT_MODEL': 'm1',
                'LOOPGT_BACKEND_REVIEWER': 'claude-code',
                'LOOPGT_MODEL_REVIEWER': 'm2',
                'LOOPGT_AUTH_REVIEWER': 'bearer',
            },
            role='reviewer')
        self.assertEqual(settings.backend, 'claude-code')
        self.assertEqual(settings.model, 'm2')
        self.assertEqual(settings.auth, 'bearer')

    def test_settings_from_environ_reads_effort_per_role(self):
        environ = {'LOOPGT_EFFORT': 'high', 'LOOPGT_EFFORT_REVIEWER': 'xhigh'}
        self.assertEqual(
            backends.settings_from_environ(environ, 'reviewer').effort, 'xhigh')
        self.assertEqual(
            backends.settings_from_environ(environ, 'prover').effort, 'high')
        self.assertIsNone(backends.settings_from_environ({}, 'x').effort)

    def test_settings_from_environ_ignores_blank_values(self):
        settings = backends.settings_from_environ(
            {
                'LOOPGT_MODEL': '  ',
                'LOOPGT_API_KEY': ''
            }, role='prover')
        self.assertEqual(settings, backends.Settings())

    def test_settings_from_environ_reads_permission_per_role(self):
        environ = {
            'LOOPGT_PERMISSION': 'auto',
            'LOOPGT_PERMISSION_PROVER': 'guarded'
        }
        self.assertEqual(
            backends.settings_from_environ(environ, 'prover').permission,
            'guarded')
        self.assertEqual(
            backends.settings_from_environ(environ, 'reviewer').permission,
            'auto')
        self.assertIsNone(backends.settings_from_environ({}, 'x').permission)

    def test_settings_from_environ_rejects_unknown_protocol_and_auth(self):
        for environ in ({
                'LOOPGT_PROTOCOL': 'smoke-signals'
        }, {
                'LOOPGT_AUTH': 'basic'
        }, {
                'LOOPGT_PERMISSION': 'yolo'
        }):
            with self.subTest(environ=environ):
                with self.assertRaises(backends.BackendError):
                    backends.settings_from_environ(environ, role='prover')


class SelectTest(unittest.TestCase):
    """Choosing a backend by name or by the endpoint's protocol."""

    def setUp(self):
        super().setUp()
        self.table = backends.load(_REPO_ROOT)
        self.endpoint = backends.Settings(base_url='https://api.example.com',
                                          protocol='openai-responses')

    def test_select_named_backend(self):
        chosen = backends.select(self.table, backends.Settings(), 'codex')
        self.assertEqual(chosen.name, 'codex')

    def test_select_command_line_name_overrides_environment(self):
        settings = backends.Settings(backend='codex')
        chosen = backends.select(self.table, settings, 'claude-code')
        self.assertEqual(chosen.name, 'claude-code')

    def test_select_by_protocol_picks_installed_speaker(self):
        chosen = backends.select(self.table,
                                 self.endpoint,
                                 is_installed=lambda executable: True)
        self.assertEqual(chosen.name, 'codex')
        anthropic = backends.Settings(base_url='https://gw.example.com',
                                      protocol='anthropic-messages')
        chosen = backends.select(self.table,
                                 anthropic,
                                 is_installed=lambda executable: True)
        self.assertEqual(chosen.name, 'claude-code')

    def test_select_by_protocol_needs_an_installed_agent(self):
        with self.assertRaisesRegex(backends.BackendError, 'Install one of'):
            backends.select(self.table,
                            self.endpoint,
                            is_installed=lambda executable: False)

    def test_select_rejects_protocol_mismatch(self):
        with self.assertRaisesRegex(backends.BackendError,
                                    'Backends for openai-responses: codex'):
            backends.select(self.table, self.endpoint, 'claude-code')

    def test_select_without_name_or_endpoint_asks_for_a_backend(self):
        with self.assertRaisesRegex(backends.BackendError, 'LOOPGT_BACKEND'):
            backends.select(self.table, backends.Settings())

    def test_select_with_endpoint_but_no_protocol_asks_for_protocol(self):
        settings = backends.Settings(base_url='https://api.example.com')
        with self.assertRaisesRegex(backends.BackendError, 'LOOPGT_PROTOCOL'):
            backends.select(self.table, settings)

    def test_select_unknown_name(self):
        with self.assertRaisesRegex(backends.BackendError, 'unknown backend'):
            backends.select(self.table, backends.Settings(), 'nope')


class ShippedBackendsTest(unittest.TestCase):
    """Command lines produced by the rows in agents/backends.json."""

    def setUp(self):
        super().setUp()
        self.table = backends.load(_REPO_ROOT)
        self.endpoint = backends.Settings(model='m1',
                                          base_url='https://api.example.com/v1',
                                          api_key=_KEY)

    def _build(self, name, settings=backends.Settings(), **options):
        return command_line.build(self.table[name],
                                  settings,
                                  _LINE,
                                  home=_HOME,
                                  **options)

    def test_load_has_claude_code_and_codex(self):
        self.assertEqual(list(self.table),
                         ['claude-code', 'codex', 'antigravity'])
        for backend in self.table.values():
            self.assertEqual(backend.version, ('--version',))

    def test_build_claude_code_agent_login(self):
        invocation = self._build('claude-code')
        self.assertEqual(
            invocation.argv, ('claude', '--settings', _CLAUDE_EXCLUDES) +
            _CLAUDE_FIXED + ('--permission-mode', 'acceptEdits', _LINE))
        self.assertEqual(invocation.env,
                         {'CLAUDE_CODE_DISABLE_AUTO_MEMORY': '1'})
        self.assertIsNone(invocation.stdin)

    def test_build_claude_code_custom_endpoint(self):
        invocation = self._build('claude-code',
                                 self.endpoint,
                                 headless=True,
                                 permission='unrestricted',
                                 extra_args=['--debug'])
        self.assertEqual(invocation.argv[0], 'claude')
        self.assertEqual(
            _settings_argument(invocation.argv), {
                'claudeMdExcludes':
                    json.loads(_CLAUDE_EXCLUDES)['claudeMdExcludes'],
                'model':
                    'm1',
                'env': {
                    'ANTHROPIC_BASE_URL': 'https://api.example.com/v1'
                },
            })
        self.assertEqual(
            invocation.argv[3:], _CLAUDE_FIXED +
            ('--permission-mode', 'bypassPermissions', '--print',
             '--output-format', 'stream-json', '--verbose', '--debug', _LINE))
        self.assertEqual(
            invocation.env, {
                'ANTHROPIC_API_KEY': _KEY,
                'CLAUDE_CODE_DISABLE_AUTO_MEMORY': '1',
                'CLAUDE_CODE_PRINT_BG_WAIT_CEILING_MS': '0'
            })
        self.assertEqual(invocation.secret_names,
                         frozenset({'ANTHROPIC_API_KEY'}))

    def test_headless_claude_code_waits_for_background_work(self):
        # Print mode otherwise stops subagents and workflows that are still
        # running ten minutes after the last turn, and the round's work is
        # left uncommitted. 0 removes that ceiling.
        headless = self._build('claude-code', headless=True, permission='auto')
        self.assertEqual(headless.env['CLAUDE_CODE_PRINT_BG_WAIT_CEILING_MS'],
                         '0')
        self.assertEqual(headless.secret_names, frozenset())
        interactive = self._build('claude-code')
        self.assertNotIn('CLAUDE_CODE_PRINT_BG_WAIT_CEILING_MS',
                         interactive.env)

    def test_build_claude_code_bearer_auth(self):
        settings = backends.Settings(api_key=_KEY, auth='bearer')
        invocation = self._build('claude-code', settings)
        self.assertEqual(invocation.env['ANTHROPIC_AUTH_TOKEN'], _KEY)
        self.assertNotIn('ANTHROPIC_API_KEY', invocation.env)

    def test_claude_code_keeps_the_users_configuration_out(self):
        # Checked with real runs (docs/agents.md, "Isolation"): user and local
        # settings with their plugins, hooks and defaults, MCP servers and
        # connectors, the personal CLAUDE.md and automatic memory stay out.
        # The shell's environment does not, but for its model and effort
        # defaults.
        for headless in (False, True):
            with self.subTest(headless=headless):
                invocation = self._build('claude-code',
                                         headless=headless,
                                         permission='auto')
                self.assertEqual(
                    invocation.argv[3:6],
                    ('--setting-sources', 'project', '--strict-mcp-config'))
                self.assertEqual(invocation.not_kept_out, ('environment',))
                self.assertTrue({
                    'ANTHROPIC_MODEL', 'CLAUDE_CODE_EFFORT_LEVEL',
                    'CLAUDE_CODE_SUBAGENT_MODEL'
                } <= invocation.unset)

    def test_build_codex_custom_endpoint_headless(self):
        invocation = self._build('codex', self.endpoint, headless=True)
        self.assertEqual(invocation.argv[0], 'codex')
        self.assertEqual(
            invocation.argv[-5:],
            ('exec', '--json', '--ignore-user-config', '--ignore-rules', _LINE))
        self.assertEqual(
            _overrides(invocation.argv), _CODEX_FIXED + [
                'sandbox_mode="workspace-write"',
                'approval_policy="never"',
                'model="m1"',
                'model_provider="loopgt"',
                'model_providers.loopgt.name="LoopGT endpoint"',
                'model_providers.loopgt.base_url="https://api.example.com/v1"',
                'model_providers.loopgt.env_key="CODEX_ENDPOINT_API_KEY"',
                'model_providers.loopgt.wire_api="responses"',
            ])
        self.assertEqual(invocation.env, {'CODEX_ENDPOINT_API_KEY': _KEY})

    def test_build_codex_agent_login_interactive(self):
        invocation = self._build('codex')
        self.assertEqual(
            _overrides(invocation.argv), _CODEX_FIXED + [
                'sandbox_mode="workspace-write"',
                'approval_policy="on-request"',
            ])
        self.assertEqual(invocation.argv[-1], _LINE)
        self.assertNotIn('exec', invocation.argv)
        self.assertEqual(invocation.env, {})

    def test_codex_keeps_out_what_it_allows(self):
        # Checked with real runs: --ignore-user-config, which only `exec`
        # takes, keeps config.toml out with its MCP servers; the personal
        # AGENTS.md and the skills in CODEX_HOME are loaded all the same.
        headless = self._build('codex', headless=True, permission='auto')
        self.assertEqual(headless.not_kept_out,
                         ('instructions', 'skills', 'environment'))
        interactive = self._build('codex')
        self.assertEqual(interactive.not_kept_out,
                         ('settings', 'instructions', 'mcp-servers', 'skills',
                          'rules', 'environment'))

    def test_build_claude_code_auto_permission(self):
        invocation = self._build('claude-code',
                                 headless=True,
                                 permission='auto')
        self.assertEqual(
            invocation.argv[3:], _CLAUDE_FIXED +
            ('--permission-mode', 'auto', '--print', '--output-format',
             'stream-json', '--verbose', _LINE))

    def test_build_codex_auto_permission_headless(self):
        invocation = self._build('codex', headless=True, permission='auto')
        self.assertEqual(
            _overrides(invocation.argv), _CODEX_FIXED + [
                'approval_policy="on-request"',
                'sandbox_mode="workspace-write"',
            ])
        # The flags belong to `exec`, so they must come after it.
        self.assertEqual(invocation.argv[-6:],
                         ('exec', '--json', '--ignore-user-config',
                          '--ignore-rules', '--approve-for-me', _LINE))

    def test_build_rejects_unknown_permission(self):
        with self.assertRaisesRegex(backends.BackendError,
                                    'unknown permission'):
            self._build('codex', permission='yolo')

    def test_build_codex_unrestricted_overrides_guarded_settings(self):
        invocation = self._build('codex', permission='unrestricted')
        self.assertEqual(
            _overrides(invocation.argv), _CODEX_FIXED + [
                'approval_policy="never"',
                'sandbox_mode="danger-full-access"',
            ])

    def test_build_codex_key_without_endpoint(self):
        invocation = self._build('codex', backends.Settings(api_key=_KEY))
        self.assertEqual(invocation.env, {'CODEX_API_KEY': _KEY})

    def test_every_run_passes_an_effort(self):
        for name, flag in (('claude-code', '--effort'), ('codex', None)):
            for effort in (None, 'xhigh'):
                with self.subTest(backend=name, effort=effort):
                    invocation = self._build(name,
                                             backends.Settings(effort=effort),
                                             headless=True,
                                             permission='auto')
                    expected = effort or 'high'
                    self.assertEqual(invocation.effort, expected)
                    if flag:
                        self.assertEqual(
                            invocation.argv[invocation.argv.index(flag) + 1],
                            expected)
                    else:
                        self.assertIn(f'model_reasoning_effort="{expected}"',
                                      _overrides(invocation.argv))

    def test_build_refuses_an_effort_the_backend_does_not_accept(self):
        with self.assertRaisesRegex(backends.BackendError, 'minimal'):
            self._build('claude-code', backends.Settings(effort='minimal'))
        self.assertEqual(
            self._build('codex', backends.Settings(effort='minimal')).effort,
            'minimal')

    def test_build_never_puts_the_key_on_the_command_line(self):
        for name, backend in self.table.items():
            for auth in backends.AUTH_SCHEMES:
                with self.subTest(backend=name, auth=auth):
                    settings = backends.Settings(model='m1',
                                                 base_url='https://x.example',
                                                 api_key=_KEY,
                                                 auth=auth)
                    invocation = command_line.build(backend, settings, _LINE)
                    self.assertNotIn(_KEY, ' '.join(invocation.argv))
                    self.assertNotIn(_KEY, json.dumps(invocation.describe()))


class AdapterTableTest(unittest.TestCase):
    """Custom rows: serialisation, rule matching and validation."""

    def _load(self, rows) -> dict[str, backends.Backend]:
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        root = pathlib.Path(temp_dir.name)
        (root / 'agents').mkdir()
        (root / 'agents' / 'backends.json').write_text(
            json.dumps({'backends': rows}))
        return backends.load(root)

    def _row(self, **overrides) -> dict:
        row = {
            'executable': 'agent',
            'protocols': ['openai-responses'],
            'effort': {
                'levels': ['low', 'high'],
                'default': 'high'
            },
        }
        row.update(overrides)
        row['rules'] = [_EFFORT_RULE, *row.get('rules', [])]
        return row

    def test_build_refuses_a_level_without_a_rule(self):
        table = self._load({
            'other':
                self._row(rules=[{
                    'when': 'unrestricted',
                    'arguments': ['--yolo']
                }])
        })
        self.assertEqual(
            command_line.build(table['other'], backends.Settings(), _LINE).argv,
            ('agent', _LINE))
        self.assertIn(
            '--yolo',
            command_line.build(table['other'],
                               backends.Settings(),
                               _LINE,
                               permission='unrestricted').argv)
        with self.assertRaisesRegex(backends.BackendError,
                                    'no rule for the permission level "auto"'):
            command_line.build(table['other'],
                               backends.Settings(),
                               _LINE,
                               permission='auto')

    def test_build_minimal_row_with_stdin_prompt(self):
        table = self._load({'other': self._row(prompt='stdin')})
        invocation = command_line.build(table['other'],
                                        backends.Settings(model='ignored'),
                                        _LINE)
        self.assertEqual(invocation.argv, ('agent',))
        self.assertEqual(invocation.stdin, _LINE)

    def test_build_rule_with_several_conditions_needs_all_of_them(self):
        table = self._load({
            'other':
                self._row(rules=[{
                    'when': ['headless', 'model'],
                    'arguments': ['--batch', '{model}']
                }])
        })
        with_model = backends.Settings(model='m1')
        headless = command_line.build(table['other'],
                                      with_model,
                                      _LINE,
                                      headless=True)
        self.assertEqual(headless.argv, ('agent', '--batch', 'm1', _LINE))
        interactive = command_line.build(table['other'], with_model, _LINE)
        self.assertEqual(interactive.argv, ('agent', _LINE))

    def test_serialise_settings_toml_values_and_nesting(self):
        table = self._load({
            'other':
                self._row(settings_format={
                    'style': 'toml-overrides',
                    'flag': '-c'
                },
                          rules=[{
                              'when': 'always',
                              'settings': {
                                  'name': 'a "quoted" value',
                                  'retries': 3,
                                  'net': {
                                      'enabled': True,
                                      'hosts': ['a', 'b']
                                  }
                              }
                          }])
        })
        invocation = command_line.build(table['other'], backends.Settings(),
                                        _LINE)
        self.assertEqual(
            invocation.argv,
            ('agent', '-c', 'name="a \\"quoted\\" value"', '-c', 'retries=3',
             '-c', 'net.enabled=true', '-c', 'net.hosts=["a", "b"]', _LINE))

    def test_build_rejects_endpoint_for_backend_without_endpoint_rule(self):
        table = self._load({'other': self._row()})
        with self.assertRaisesRegex(backends.BackendError, 'custom base URL'):
            command_line.build(table['other'],
                               backends.Settings(base_url='https://x.example'),
                               _LINE)

    def test_load_rejects_key_outside_environment(self):
        leaks = (
            {
                'when': 'key',
                'arguments': ['--key', '{api_key}']
            },
            {
                'when': 'key',
                'settings': {
                    'auth': {
                        'token': '{api_key}'
                    }
                }
            },
        )
        for rule in leaks:
            with self.subTest(rule=rule):
                row = self._row(settings_format={
                    'style': 'json-object',
                    'flag': '--settings'
                },
                                rules=[rule])
                with self.assertRaisesRegex(backends.BackendError,
                                            'command line'):
                    self._load({'leaky': row})

    def test_load_rejects_malformed_rows(self):
        bad_rows = (
            {},
            {
                'x': {
                    'protocols': ['openai-responses']
                }
            },
            {
                'x': self._row(protocols=[])
            },
            {
                'x': self._row(protocols=['carrier-pigeon'])
            },
            {
                'x': self._row(prompt='telepathy')
            },
            {
                'x': self._row(surprise=1)
            },
            {
                'x': self._row(rules=[{
                    'when': 'full-moon'
                }])
            },
            {
                'x': self._row(rules=[{
                    'arguments': ['--x']
                }])
            },
            {
                'x':
                    self._row(rules=[{
                        'when': 'always',
                        'environment': {
                            'A': 1
                        }
                    }])
            },
            {
                'x': self._row(rules=[{
                    'when': 'always',
                    'settings': {
                        'a': 1
                    }
                }])
            },
            {
                'x': self._row(settings_format={'style': 'yaml'})
            },
        )
        for rows in bad_rows:
            with self.subTest(rows=rows):
                with self.assertRaises(backends.BackendError):
                    self._load(rows)

    def test_effort_comes_from_the_settings_or_the_row(self):
        table = self._load({'other': self._row()})
        self.assertEqual(
            command_line.build(table['other'], backends.Settings(), _LINE).env,
            {'AGENT_EFFORT': 'high'})
        low = command_line.build(table['other'],
                                 backends.Settings(effort='low'), _LINE)
        self.assertEqual((low.effort, low.env), ('low', {
            'AGENT_EFFORT': 'low'
        }))
        with self.assertRaisesRegex(backends.BackendError, 'does not accept'):
            command_line.build(table['other'], backends.Settings(effort='max'),
                               _LINE)

    def test_build_refuses_a_row_that_does_not_pass_the_effort(self):
        without_effort = self._row()
        del without_effort['effort']
        without_rule = self._row()
        without_rule['rules'] = [{
            'when': 'headless',
            'arguments': ['--effort', '{effort}']
        }]
        table = self._load({'a': without_effort, 'b': without_rule})
        with self.assertRaisesRegex(backends.BackendError,
                                    'declares no reasoning effort'):
            command_line.build(table['a'], backends.Settings(), _LINE)
        # A rule that only some runs match does not pass it to every run.
        with self.assertRaisesRegex(backends.BackendError,
                                    'no rule that passes'):
            command_line.build(table['b'], backends.Settings(), _LINE)
        self.assertEqual(
            command_line.build(table['b'],
                               backends.Settings(),
                               _LINE,
                               headless=True).argv,
            ('agent', '--effort', 'high', _LINE))

    def test_null_in_the_environment_removes_a_variable(self):
        table = self._load({
            'other':
                self._row(rules=[{
                    'when': 'always',
                    'environment': {
                        'A': None,
                        'B': None
                    }
                }, {
                    'when': 'headless',
                    'environment': {
                        'B': 'set again'
                    }
                }])
        })
        interactive = command_line.build(table['other'], backends.Settings(),
                                         _LINE)
        self.assertEqual(interactive.unset, frozenset({'A', 'B'}))
        self.assertNotIn('B', interactive.env)
        headless = command_line.build(table['other'],
                                      backends.Settings(),
                                      _LINE,
                                      headless=True)
        self.assertEqual(headless.unset, frozenset({'A'}))
        self.assertEqual(headless.env['B'], 'set again')
        self.assertEqual(headless.describe()['unset'], ['A'])

    def test_what_is_not_kept_out_follows_the_matching_rules(self):
        table = self._load({
            'other':
                self._row(user_config=['environment', 'settings', 'plugins'],
                          rules=[{
                              'when': 'always',
                              'arguments': ['--no-plugins'],
                              'isolates': ['plugins']
                          }, {
                              'when': 'headless',
                              'arguments': ['--no-settings'],
                              'isolates': ['settings']
                          }])
        })
        interactive = command_line.build(table['other'], backends.Settings(),
                                         _LINE)
        self.assertEqual(interactive.not_kept_out, ('settings', 'environment'))
        headless = command_line.build(table['other'],
                                      backends.Settings(),
                                      _LINE,
                                      headless=True)
        self.assertEqual(headless.not_kept_out, ('environment',))
        self.assertEqual(headless.describe()['user_config_not_kept_out'],
                         ['environment'])
        nothing = self._load({'other': self._row()})['other']
        self.assertEqual(
            command_line.build(nothing, backends.Settings(),
                               _LINE).not_kept_out, ())

    def test_home_fills_its_placeholder(self):
        table = self._load({
            'other':
                self._row(rules=[{
                    'when': 'always',
                    'arguments': ['--skip', '{home}/.agent/notes.md']
                }])
        })
        invocation = command_line.build(table['other'],
                                        backends.Settings(),
                                        _LINE,
                                        home='/home/u')
        self.assertEqual(invocation.argv,
                         ('agent', '--skip', '/home/u/.agent/notes.md', _LINE))

    def test_load_rejects_malformed_effort_isolation_and_report(self):
        bad_rows = (
            self._row(effort={
                'levels': [],
                'default': 'high'
            }),
            self._row(effort={
                'levels': ['low'],
                'default': 'high'
            }),
            self._row(effort={
                'levels': ['Low'],
                'default': 'Low'
            }),
            self._row(effort='high'),
            self._row(report='smoke-signals'),
            self._row(version='--version'),
            self._row(user_config=['dreams']),
            self._row(rules=[{
                'when': 'always',
                'isolates': ['plugins']
            }]),
            self._row(user_config=['plugins'],
                      rules=[{
                          'when': 'always',
                          'isolates': 'plugins'
                      }]),
        )
        for row in bad_rows:
            with self.subTest(row=row):
                with self.assertRaises(backends.BackendError):
                    self._load({'x': row})

    def test_load_missing_table_raises(self):
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        with self.assertRaises(backends.BackendError):
            backends.load(pathlib.Path(temp_dir.name))


if __name__ == '__main__':
    unittest.main()
