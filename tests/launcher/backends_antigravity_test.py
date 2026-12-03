"""Tests for the antigravity row: effort in the model's name, prompt flag."""

import json
import pathlib
import tempfile
import unittest

from loopgt.launcher import backends
from loopgt.launcher import command_line

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
_LINE = 'Read the file runs/r1/prompt.md.'
_KEY = 'gemini-key-123'


class AntigravityRowTest(unittest.TestCase):
    """Command lines of the shipped antigravity row (agy 1.5.18)."""

    def setUp(self):
        super().setUp()
        self.row = backends.load(_REPO_ROOT)['antigravity']

    def _build(self, settings=backends.Settings(), **options):
        return command_line.build(self.row,
                                  settings,
                                  _LINE,
                                  run_dir='runs/r1',
                                  **options)

    def test_headless_auto_run(self):
        # Auto mode through the settings: --mode auto is checked before agy
        # knows the account, and then wrongly says it is not available.
        invocation = self._build(headless=True, permission='auto')
        self.assertEqual(
            invocation.argv,
            ('agy', '--settings', '{"agentMode": "auto"}', '--model',
             'gemini-4-hydrogen-high', '--output-format', 'stream-json',
             '--print-timeout', '0s', '--log-file', 'runs/r1/agent.log',
             '--print', _LINE))
        self.assertEqual((invocation.model, invocation.effort),
                         ('gemini-4-hydrogen', 'high'))
        self.assertEqual(invocation.env, {})

    def test_interactive_and_unrestricted_runs(self):
        self.assertEqual(self._build().argv,
                         ('agy', '--model', 'gemini-4-hydrogen-high', '--mode',
                          'accept-edits', '--prompt-interactive', _LINE))
        self.assertEqual(
            self._build(headless=True, permission='unrestricted').argv[3],
            '--dangerously-skip-permissions')

    def test_the_prompt_flag_stands_right_before_the_prompt(self):
        # agy's --print takes the next argument as the prompt.
        argv = self._build(headless=True,
                           permission='auto',
                           extra_args=['--add-dir', '/data']).argv
        self.assertEqual(argv[-4:], ('--add-dir', '/data', '--print', _LINE))

    def test_effort_goes_into_the_model_name_and_is_recorded_apart(self):
        cases = (
            (backends.Settings(effort='low'), 'gemini-4-hydrogen-low',
             'gemini-4-hydrogen', 'low'),
            (backends.Settings(model='gemini-4-hydrogen-xhigh'),
             'gemini-4-hydrogen-xhigh', 'gemini-4-hydrogen', 'xhigh'),
            (backends.Settings(model='gemini-4-hydrogen-medium',
                               effort='medium'), 'gemini-4-hydrogen-medium',
             'gemini-4-hydrogen', 'medium'),
            (backends.Settings(model='gemini-3.8-flash', effort='medium'),
             'gemini-3.8-flash-medium', 'gemini-3.8-flash', 'medium'),
        )
        for settings, slug, model, effort in cases:
            with self.subTest(settings=settings):
                invocation = self._build(settings,
                                         headless=True,
                                         permission='auto')
                argv = invocation.argv
                self.assertEqual(argv[argv.index('--model') + 1], slug)
                self.assertEqual((invocation.model, invocation.effort),
                                 (model, effort))
                self.assertEqual(invocation.describe()['model'], model)

    def test_a_model_and_an_effort_that_disagree_are_refused(self):
        with self.assertRaisesRegex(backends.BackendError, 'disagree'):
            self._build(
                backends.Settings(model='gemini-4-hydrogen-low', effort='high'))
        with self.assertRaisesRegex(backends.BackendError, 'does not accept'):
            self._build(backends.Settings(effort='max'))

    def test_a_headless_auto_run_is_checked_for_auto_mode(self):
        # docs/agents.md, "The antigravity row". Only a headless run is
        # checked; an interactive one shows its mode on screen.
        auto = self._build(headless=True, permission='auto')
        self.assertEqual(
            auto.stop_if_printed,
            ('auto is not available', 'auto mode is not available'))
        self.assertEqual((auto.log_file, auto.log_line, auto.log_must_show),
                         ('runs/r1/agent.log', '] SetCycleMode called: ',
                          '] SetCycleMode called: auto'))
        for options in ({
                'permission': 'auto'
        }, {
                'headless': True,
                'permission': 'unrestricted'
        }):
            with self.subTest(options=options):
                invocation = self._build(**options)
                self.assertEqual(
                    (invocation.stop_if_printed, invocation.log_file,
                     invocation.log_must_show), ((), None, None))
                self.assertNotIn('--log-file', invocation.argv)
        with self.assertRaisesRegex(backends.BackendError, 'run directory'):
            command_line.build(self.row,
                               backends.Settings(),
                               _LINE,
                               headless=True,
                               permission='auto')

    def test_nothing_of_the_users_configuration_is_kept_out(self):
        # agy has no flag or variable that skips ~/.gemini: checked with its
        # documentation and real runs (docs/agents.md, "Isolation").
        for headless in (False, True):
            self.assertEqual(
                self._build(headless=headless, permission='auto').not_kept_out,
                ('settings', 'instructions', 'plugins', 'mcp-servers', 'skills',
                 'hooks', 'environment'))

    def test_key_and_endpoint_follow_the_documentation(self):
        invocation = self._build(
            backends.Settings(api_key=_KEY, base_url='https://gateway.example'))
        settings = json.loads(
            invocation.argv[invocation.argv.index('--settings') + 1])
        self.assertEqual(settings, {'modelProvider': 'gemini'})
        self.assertEqual(
            invocation.env, {
                'GEMINI_API_KEY': _KEY,
                'GOOGLE_GEMINI_BASE_URL': 'https://gateway.example'
            })
        self.assertNotIn(_KEY, ' '.join(invocation.argv))
        auto = self._build(backends.Settings(api_key=_KEY),
                           headless=True,
                           permission='auto')
        self.assertEqual(
            json.loads(auto.argv[auto.argv.index('--settings') + 1]), {
                'agentMode': 'auto',
                'modelProvider': 'gemini'
            })

    def test_select_by_the_gemini_protocol(self):
        table = backends.load(_REPO_ROOT)
        settings = backends.Settings(base_url='https://gateway.example',
                                     protocol='gemini')
        chosen = backends.select(table, settings, is_installed=lambda _: True)
        self.assertEqual(chosen.name, 'antigravity')


class ModelEffortRuleTest(unittest.TestCase):
    """The rules of a row whose effort is part of the model's name."""

    def _load(self, row):
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        root = pathlib.Path(temp_dir.name)
        (root / 'agents').mkdir()
        (root / 'agents' / 'backends.json').write_text(
            json.dumps({'backends': {
                'x': row
            }}))
        return backends.load(root)['x']

    def _row(self, **overrides):
        row = {
            'executable': 'agent',
            'protocols': ['gemini'],
            'effort': {
                'levels': ['low', 'high'],
                'default': 'high',
                'separator': '-'
            },
            'default_model': 'm',
            'rules': [{
                'when': 'model',
                'arguments': ['--model', '{model}']
            }],
        }
        row.update(overrides)
        return row

    def test_separator_and_default_model_go_together(self):
        for row in (self._row(default_model=None),
                    self._row(effort={
                        'levels': ['low'],
                        'default': 'low'
                    }),
                    self._row(effort={
                        'levels': ['low'],
                        'default': 'low',
                        'separator': ''
                    })):
            with self.subTest(row=row):
                if row.get('default_model') is None:
                    del row['default_model']
                with self.assertRaises(backends.BackendError):
                    self._load(row)

    def test_the_model_must_carry_the_effort(self):
        row = self._load(
            self._row(rules=[{
                'when': 'headless',
                'arguments': ['--model', '{model}']
            }]))
        with self.assertRaisesRegex(backends.BackendError, r'\{model\}'):
            command_line.build(row, backends.Settings(), _LINE)
        self.assertEqual(
            command_line.build(row, backends.Settings(), _LINE,
                               headless=True).argv,
            ('agent', '--model', 'm-high', _LINE))

    def test_prompt_flag_and_stop_texts_are_checked(self):
        for key, value in (('prompt_flag', 'print'), ('stop_if_printed', ''),
                           ('stop_if_printed',
                            ['']), ('stop_unless_logged',
                                    '--log-file'), ('stop_unless_logged', {
                                        'flag': 'log-file',
                                        'line': 'x',
                                        'text': 'x'
                                    }), ('stop_unless_logged', {
                                        'flag': '--log-file',
                                        'line': 'x',
                                        'text': ''
                                    }), ('stop_unless_logged', {
                                        'flag': '--log-file',
                                        'text': 'x'
                                    })):
            with self.subTest(key=key, value=value):
                with self.assertRaises(backends.BackendError):
                    self._load(
                        self._row(rules=[{
                            'when': 'always',
                            'arguments': ['--model', '{model}'],
                            key: value
                        }]))

    def test_rows_without_a_separator_keep_their_model(self):
        codex = backends.load(_REPO_ROOT)['codex']
        self.assertEqual(
            command_line.model_and_effort(codex,
                                          backends.Settings(model='m-low')),
            ('m-low', 'high'))
        self.assertEqual(
            command_line.model_and_effort(codex, backends.Settings()),
            (None, 'high'))


if __name__ == '__main__':
    unittest.main()
