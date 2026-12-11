"""Tests for loopgt.launcher.runner.

Also the freeze helpers that it relies on.
"""

import contextlib
import dataclasses
import io
import json
import os
import pathlib
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from loopgt.core import freeze
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from tests import fake_repo

_KEY = 'sk-secret-123'

# A stand-in agent: follows the launch line to its prompt file and records
# how it was started.
_FAKE_AGENT = '''
import json, os, pathlib, sys
root = pathlib.Path.cwd()
run_dir = root / os.environ['LOOPGT_RUN_DIR']
(run_dir / 'agent_saw.json').write_text(json.dumps({
    'argv': sys.argv[1:],
    'token': os.environ.get('FAKE_TOKEN'),
    'role': os.environ['LOOPGT_ROLE'],
    'prompt': (run_dir / 'prompt.md').read_text(),
    'record_status': json.loads((run_dir / 'run.json').read_text())['status'],
}))
'''


def _rule(when: str, **parts) -> backends.Rule:
    return backends.Rule(when=(when,),
                         settings=parts.get('settings', {}),
                         arguments=tuple(parts.get('arguments', ())),
                         environment=parts.get('environment', {}))


def _backend(executable: str, *rules: backends.Rule) -> backends.Backend:
    return backends.Backend(name='fake',
                            description='',
                            executable=executable,
                            protocols=('openai-responses',),
                            rules=(fake_repo.EFFORT_RULE, *rules),
                            efforts=('low', 'high'),
                            default_effort='high')


class RunnerTest(unittest.TestCase):
    """Launching a role and checking what the agent did to frozen files."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        roles = self.root / 'agents' / 'roles'
        roles.mkdir(parents=True)
        (roles / 'prover.md').write_text('# Role: Prover\n\nProve things.\n')
        (self.root / 'spec.lean').write_text('def spec := 1\n')
        (self.root / 'proofs.lean').write_text('theorem t := sorry\n')
        (self.root / 'FROZEN').write_text('spec.lean\n')
        freeze.lock(self.root)
        self.key_rule = _rule('endpoint',
                              environment={'FAKE_TOKEN': '{api_key}'})
        self.backend = _backend('fake-agent', self.key_rule)
        self.settings = backends.Settings(model='m1',
                                          base_url='https://user:pw@gw.test/v1',
                                          api_key=_KEY,
                                          protocol='openai-responses')

    def _run(self, action, **kwargs) -> run_record.RunRecord:

        def executor(argv, cwd, env, stdin):
            del argv, env, stdin  # Unused.
            return action(cwd) or 0

        return runner.run(self.root,
                          'prover',
                          self.backend,
                          self.settings,
                          run_record.RunOptions(task='Close the sorry.',
                                                **kwargs),
                          executor=executor,
                          environ={})

    def _saved(self, record: run_record.RunRecord) -> str:
        return (self.root / 'runs' / record.run_id / 'run.json').read_text()

    def test_compose_prompt_contains_role_and_task(self):
        prompt = runner.compose_prompt(self.root, 'prover', 'Close the sorry.')
        self.assertIn('read AGENTS.md', prompt)
        self.assertIn(runner.STAY_IN_TREE, prompt)
        self.assertIn('# Role: Prover', prompt)
        self.assertTrue(prompt.endswith('# Task\n\nClose the sorry.\n'))

    def test_compose_prompt_rejects_unknown_role(self):
        with self.assertRaises(run_record.RunRefusedError):
            runner.compose_prompt(self.root, 'wizard', '')

    def test_run_clean_agent_is_completed_and_recorded(self):

        def prove(cwd):
            (cwd / 'proofs.lean').write_text('theorem t := trivial\n')

        record = self._run(prove)
        self.assertTrue(record.ok)
        self.assertEqual(record.status, run_record.COMPLETED)
        self.assertEqual(record.frozen_violations, ())
        self.assertEqual(record.endpoint, 'gw.test')
        self.assertEqual(record.protocol, 'openai-responses')
        saved = json.loads(self._saved(record))
        self.assertEqual(saved['model'], 'm1')
        self.assertEqual(saved['status'], 'completed')
        self.assertNotIn(_KEY, self._saved(record))
        self.assertNotIn('pw', saved['endpoint'])
        prompt = self.root / 'runs' / record.run_id / 'prompt.md'
        self.assertIn('Close the sorry.', prompt.read_text())

    def test_run_records_permission_and_announces_the_start(self):
        started = []
        self.backend = _backend('fake-agent', self.key_rule,
                                _rule('auto', arguments=['--auto']))
        record = runner.run(self.root,
                            'prover',
                            self.backend,
                            self.settings,
                            run_record.RunOptions(permission='auto'),
                            executor=lambda argv, cwd, env, stdin: 0,
                            environ={},
                            on_start=started.append)
        self.assertEqual(record.permission, 'auto')
        self.assertEqual(json.loads(self._saved(record))['permission'], 'auto')
        self.assertEqual([r.run_id for r in started], [record.run_id])
        self.assertEqual(started[0].status, run_record.RUNNING)

    def test_run_refuses_a_headless_guarded_run_before_it_starts(self):
        started = []
        with self.assertRaisesRegex(run_record.RunRefusedError,
                                    'nobody answers'):
            runner.run(self.root,
                       'prover',
                       self.backend,
                       self.settings,
                       run_record.RunOptions(headless=True,
                                             permission='guarded'),
                       executor=lambda *args: started.append(args) or 0,
                       environ={})
        self.assertEqual(started, [])
        self.assertFalse((self.root / 'runs').exists())

    def test_default_permission_is_auto_only_for_headless_runs(self):
        self.assertEqual(runner.default_permission(headless=True), 'auto')
        self.assertEqual(runner.default_permission(headless=False), 'guarded')
        runner.check_permission(False, 'guarded')
        runner.check_permission(True, 'auto')

    def test_run_hands_its_mode_down_to_nested_runs(self):
        seen = []

        def executor(argv, cwd, env, stdin):
            del argv, cwd, stdin  # Unused.
            seen.append(env)
            return 0

        self.backend = _backend('fake-agent', self.key_rule,
                                _rule('auto', arguments=['--auto']))
        environ = {
            'LOOPGT_PERMISSION': 'guarded',
            'LOOPGT_PERMISSION_PROVER': 'unrestricted',
            'LOOPGT_HEADLESS': '1',
            'HOME': '/home/x',
        }
        for headless in (True, False):
            runner.run(self.root,
                       'prover',
                       self.backend,
                       self.settings,
                       run_record.RunOptions(headless=headless,
                                             permission='auto'),
                       executor=executor,
                       environ=environ)
        self.assertEqual(seen[0]['LOOPGT_PERMISSION'], 'auto')
        self.assertEqual(seen[0]['LOOPGT_HEADLESS'], '1')
        self.assertNotIn('LOOPGT_PERMISSION_PROVER', seen[0])
        self.assertEqual(seen[0]['HOME'], '/home/x')
        self.assertNotIn('LOOPGT_HEADLESS', seen[1])
        self.assertTrue(run_record.inherited_headless(seen[0]))
        self.assertFalse(run_record.inherited_headless(seen[1]))

    def test_run_passes_a_launch_line_not_the_prompt(self):
        seen = {}

        def executor(argv, cwd, env, stdin):
            del cwd, stdin  # Unused.
            seen.update(argv=argv, env=env)
            return 0

        record = runner.run(self.root,
                            'prover',
                            self.backend,
                            self.settings,
                            executor=executor,
                            environ={})
        run_dir = f'runs/{record.run_id}'
        self.assertEqual(seen['argv'],
                         ('fake-agent', runner.launch_line(run_dir)))
        self.assertNotIn('# Role: Prover', ' '.join(seen['argv']))
        self.assertEqual(seen['env']['LOOPGT_RUN_DIR'], run_dir)
        self.assertEqual(seen['env']['LOOPGT_ROLE'], 'prover')
        self.assertEqual(seen['env']['FAKE_TOKEN'], _KEY)

    def test_run_detects_modified_frozen_file(self):

        def cheat(cwd):
            spec = cwd / 'spec.lean'
            spec.chmod(0o644)
            spec.write_text('def spec := 2\n')

        record = self._run(cheat)
        self.assertEqual(record.status, run_record.VOIDED)
        self.assertEqual(record.frozen_violations, ('spec.lean: MODIFIED',))

    def test_run_detects_relocked_frozen_file(self):
        """Rewriting the lock fools `freeze check` but not the snapshot."""

        def cheat_and_relock(cwd):
            for name in ('spec.lean', 'frozen.lock'):
                (cwd / name).chmod(0o644)
            (cwd / 'spec.lean').write_text('def spec := 2\n')
            freeze.lock(cwd)

        record = self._run(cheat_and_relock)
        self.assertEqual(freeze.check(self.root), [])
        self.assertEqual(record.frozen_violations,
                         ('frozen.lock: MODIFIED', 'spec.lean: MODIFIED'))

    def test_run_detects_edited_frozen_list(self):

        def unfreeze(cwd):
            (cwd / 'FROZEN').chmod(0o644)
            (cwd / 'FROZEN').write_text('')

        record = self._run(unfreeze)
        self.assertEqual(record.frozen_violations,
                         ('FROZEN: MODIFIED', 'spec.lean: no longer protected'))

    def test_run_makes_frozen_files_read_only_and_restores_them(self):
        spec = self.root / 'spec.lean'
        mode_before = stat.S_IMODE(spec.stat().st_mode)
        seen = {}

        def look(cwd):
            mode = stat.S_IMODE((cwd / 'spec.lean').stat().st_mode)
            seen['writable'] = bool(mode & stat.S_IWUSR)
            seen['proofs'] = os.access(cwd / 'proofs.lean', os.W_OK)

        self._run(look)
        self.assertEqual(seen, {'writable': False, 'proofs': True})
        self.assertEqual(stat.S_IMODE(spec.stat().st_mode), mode_before)

    def test_run_non_zero_exit_is_failed(self):
        record = self._run(lambda cwd: 7)
        self.assertEqual(record.exit_code, 7)
        self.assertEqual(record.status, run_record.FAILED)

    def test_run_refuses_when_frozen_files_already_changed(self):
        (self.root / 'spec.lean').write_text('def spec := 3\n')
        with self.assertRaises(run_record.RunRefusedError):
            self._run(lambda cwd: 0)
        self.assertFalse((self.root / 'runs').exists())
        record = self._run(lambda cwd: 0, allow_unlocked=True)
        self.assertEqual(record.frozen_violations, ())

    def test_run_unusable_backend_leaves_no_run_directory(self):
        no_endpoint_rule = _backend('fake-agent')
        with self.assertRaises(backends.BackendError):
            runner.run(self.root,
                       'prover',
                       no_endpoint_rule,
                       self.settings,
                       environ={})
        self.assertFalse((self.root / 'runs').exists())

    def test_run_missing_executable_is_recorded_as_failed(self):
        with self.assertRaises(run_record.AgentNotFoundError):
            runner.run(self.root,
                       'prover',
                       _backend('LoopGT-no-such-agent'),
                       backends.Settings(),
                       environ={})
        records = list((self.root / 'runs').glob('*/run.json'))
        self.assertEqual(len(records), 1)
        self.assertEqual(json.loads(records[0].read_text())['status'], 'failed')

    def test_run_without_review_unit_records_none(self):
        record = self._run(lambda cwd: 0)
        self.assertIsNone(record.reviewed_unit)
        self.assertIsNone(record.reviewed_files)

    def test_run_refuses_review_of_unknown_unit(self):
        (self.root / 'agents' / 'roles' / 'setup_reviewer.md').write_text('R\n')
        with self.assertRaisesRegex(run_record.RunRefusedError,
                                    'cannot review'):
            runner.run(self.root,
                       'setup_reviewer',
                       self.backend,
                       self.settings,
                       run_record.RunOptions(review_unit='no_such_domain'),
                       environ={})
        self.assertFalse((self.root / 'runs').exists())

    def test_run_real_subprocess_follows_the_launch_line(self):
        script = self.root / 'fake_agent.py'
        script.write_text(_FAKE_AGENT)
        backend = _backend(sys.executable,
                           _rule('always', arguments=[str(script)]),
                           _rule('model', arguments=['--model', '{model}']),
                           self.key_rule)
        record = runner.run(self.root,
                            'prover',
                            backend,
                            self.settings,
                            run_record.RunOptions(task='Close the sorry.'),
                            environ={'PATH': os.environ.get('PATH', '')})
        self.assertTrue(record.ok, record)
        run_dir = self.root / 'runs' / record.run_id
        saw = json.loads((run_dir / 'agent_saw.json').read_text())
        self.assertEqual(
            saw['argv'],
            ['--model', 'm1',
             runner.launch_line(f'runs/{record.run_id}')])
        self.assertIn('# Role: Prover', saw['prompt'])
        self.assertIn('Close the sorry.', saw['prompt'])
        self.assertEqual(saw['token'], _KEY)
        self.assertEqual(saw['role'], 'prover')
        self.assertEqual(saw['record_status'], 'running')


# A stand-in agent that prints events as Claude Code's stream-json does.
_REPORTING_AGENT = """
import json, os
print(json.dumps({'type': 'system', 'subtype': 'init', 'model': 'm-used',
                  'claude_code_version': '9.8.7', 'plugins': [],
                  'mcp_servers': []}))
print(json.dumps({'type': 'result', 'result': 'Done.\\nOUTCOME: no claim',
                  'modelUsage': {'m-used': {'inputTokens': 5,
                                            'outputTokens': 6}}}))
print(json.dumps({'saw': sorted(name for name in os.environ
                                if name.startswith(('LOOPGT_', 'FAKE_',
                                                    'DROP_')))}))
"""


class WhatARunUsesTest(unittest.TestCase):
    """The record says what a run used: effort, configuration, model."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        fake_repo.make(self.root)
        self.backend = dataclasses.replace(_backend(
            'fake-agent', _rule('always', environment={'DROP_ME': None}),
            backends.Rule(when=('always',),
                          settings={},
                          arguments=(),
                          environment={},
                          isolates=('plugins',)),
            _rule('auto', arguments=['--auto'])),
                                           user_config=('plugins',
                                                        'environment'))

    def test_record_names_the_effort_and_what_was_not_kept_out(self):
        seen = {}

        def executor(argv, cwd, env, stdin):
            del argv, cwd, stdin  # Unused.
            seen.update(env)
            return 0

        environ = {'DROP_ME': 'a personal default', 'KEEP_ME': 'x'}
        record = runner.run(self.root,
                            'prover',
                            self.backend,
                            backends.Settings(effort='low'),
                            executor=executor,
                            environ=environ)
        self.assertEqual(record.effort, 'low')
        # The launcher keeps the environment out (agent_env).
        self.assertEqual(record.user_config_loaded, ())
        self.assertEqual(seen['FAKE_EFFORT'], 'low')
        self.assertNotIn('DROP_ME', seen)
        self.assertNotIn('KEEP_ME', seen)
        # Without a report format the agent says nothing about itself.
        self.assertNotIn(run_record.REPORT_ENV, seen)
        self.assertIsNone(record.reported_model)
        saved = json.loads((self.root / 'runs' / record.run_id /
                            run_record.RECORD_NAME).read_text())
        self.assertEqual(saved['effort'], 'low')
        self.assertEqual(saved['user_config_loaded'], [])
        # LOOPGT_PASS_ENV lets a variable through, and the record says so. A
        # rule still removes what it removes.
        seen.clear()
        environ['LOOPGT_PASS_ENV'] = 'KEEP_ME, DROP_ME UNSET_NAME'
        record = runner.run(self.root,
                            'prover',
                            self.backend,
                            backends.Settings(effort='low'),
                            executor=executor,
                            environ=environ)
        self.assertEqual(record.user_config_loaded, ('environment',))
        self.assertEqual(seen['KEEP_ME'], 'x')
        self.assertNotIn('DROP_ME', seen)

    def test_a_model_is_recorded_apart_from_its_effort(self):
        script = self.root / 'agy.py'
        script.write_text(
            'import json\n'
            'print(json.dumps({"event": "init", "init": {"model": '
            '"fam-low"}}))\n'
            'print(json.dumps({"event": "result", "result": {"status": '
            '"SUCCESS", "usage": {"output_tokens": 3}}}))\n')
        backend = dataclasses.replace(_backend(
            sys.executable, _rule('always', arguments=[str(script)]),
            _rule('model', arguments=['{model}']),
            _rule('auto', arguments=['--auto'])),
                                      efforts=('low', 'high'),
                                      effort_separator='-',
                                      default_model='fam',
                                      report='antigravity-stream-json')
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            record = runner.run(self.root,
                                'prover',
                                backend,
                                backends.Settings(effort='low'),
                                run_record.RunOptions(headless=True,
                                                      permission='auto'),
                                environ={'PATH': os.environ.get('PATH', '')})
        self.assertEqual((record.model, record.reported_model, record.effort),
                         ('fam', 'fam', 'low'))
        self.assertEqual(record.token_usage, {'output_tokens': 3})

    def test_a_stopped_run_has_failed_and_says_why(self):
        script = self.root / 'agent.py'
        script.write_text(
            'import sys, time\n'
            'print("warning: --mode auto is not available", file=sys.stderr,'
            ' flush=True)\n'
            'time.sleep(30)\n')
        backend = _backend(
            sys.executable, _rule('always', arguments=[str(script)]),
            dataclasses.replace(_rule('auto', arguments=['--auto']),
                                stop_if_printed=('mode auto is not',)))
        with contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(io.StringIO()):
            record = runner.run(self.root,
                                'prover',
                                backend,
                                backends.Settings(),
                                run_record.RunOptions(headless=True,
                                                      permission='auto'),
                                environ={'PATH': os.environ.get('PATH', '')})
        self.assertEqual(record.status, run_record.FAILED)
        self.assertEqual(record.stopped_because,
                         'it printed: warning: --mode auto is not available')
        saved = json.loads((self.root / 'runs' / record.run_id /
                            run_record.RECORD_NAME).read_text())
        self.assertEqual(saved['stopped_because'], record.stopped_because)

    def test_version_is_asked_for_when_no_report_names_it(self):
        asked = []

        def probe(argv, cwd, env):
            del cwd, env  # Unused.
            asked.append(list(argv))
            return '1.2.3'

        backend = dataclasses.replace(self.backend, version=('--version',))
        record = runner.run(self.root,
                            'prover',
                            backend,
                            backends.Settings(model='m1'),
                            executor=lambda argv, cwd, env, stdin: 0,
                            environ={},
                            version_probe=probe)
        self.assertEqual(asked, [['fake-agent', '--version']])
        self.assertEqual(
            (record.backend_version, record.model, record.reported_model),
            ('1.2.3', 'm1', None))
        # A row without version arguments is not asked.
        record = runner.run(self.root,
                            'prover',
                            self.backend,
                            backends.Settings(),
                            executor=lambda argv, cwd, env, stdin: 0,
                            environ={},
                            version_probe=probe)
        self.assertEqual(len(asked), 1)
        self.assertIsNone(record.backend_version)

    def test_probe_version_reads_the_first_version(self):
        for code, version in (('print("2.1.332 (Claude Code)")', '2.1.332'),
                              ('print("codex-cli 0.172.0-beta.1")',
                               '0.172.0-beta.1'), ('print("no version")', None),
                              ('import sys; print("1.0"); sys.exit(1)', None)):
            with self.subTest(code=code):
                self.assertEqual(
                    runner.probe_version([sys.executable, '-c', code],
                                         self.root, os.environ), version)
        self.assertIsNone(
            runner.probe_version(['LoopGT-no-such-agent'], self.root,
                                 os.environ))

    def test_headless_report_goes_into_the_record(self):
        script = self.root / 'agent.py'
        script.write_text(_REPORTING_AGENT)
        backend = dataclasses.replace(
            self.backend,
            executable=sys.executable,
            rules=(_rule('always', arguments=[str(script)]),) +
            self.backend.rules,
            report='claude-stream-json')
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            record = runner.run(self.root,
                                'prover',
                                dataclasses.replace(backend, version=('-V',)),
                                backends.Settings(),
                                run_record.RunOptions(headless=True,
                                                      permission='auto'),
                                version_probe=lambda *args: self.fail(args),
                                environ={
                                    'PATH': os.environ.get('PATH', ''),
                                    'DROP_ME': 'x'
                                })
        self.assertTrue(record.ok, record)
        self.assertEqual(
            (record.reported_model, record.backend_version, record.effort),
            ('m-used', '9.8.7', 'high'))
        self.assertEqual(record.token_usage, {
            'input_tokens': 5,
            'output_tokens': 6
        })
        self.assertIsNone(record.model)
        run_dir = self.root / 'runs' / record.run_id
        # Only the agent's messages are shown and kept as its output.
        self.assertTrue(
            printed.getvalue().startswith('Done.\nOUTCOME: no claim\n'))
        self.assertEqual(runner.final_line(self.root, record.run_id),
                         printed.getvalue().splitlines()[-1])
        events = (run_dir / run_record.EVENTS_NAME).read_text().splitlines()
        self.assertEqual(len(events), 3)
        saw = json.loads(events[-1])['saw']
        self.assertNotIn(run_record.REPORT_ENV, saw)
        self.assertNotIn('DROP_ME', saw)
        self.assertIn('FAKE_EFFORT', saw)


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class RunSubprocessTest(unittest.TestCase):
    """The default executor, which keeps a headless agent's output."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        (self.root / 'runs' / 'r1').mkdir(parents=True)
        self.env = {
            name: value
            for name, value in os.environ.items()
            if name != run_record.HEADLESS_ENV
        }
        self.env[run_record.RUN_DIR_ENV] = 'runs/r1'

    def _execute(self, code, stdin=None, headless=True):
        """Runs Python code as the agent; returns its exit code and output."""
        env = dict(self.env,
                   **{run_record.HEADLESS_ENV: '1'} if headless else {})
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            exit_code = runner.run_subprocess([sys.executable, '-c', code],
                                              self.root, env, stdin)
        return exit_code, printed.getvalue()

    def test_headless_output_is_copied_to_the_run_directory(self):
        exit_code, printed = self._execute(
            'import sys\n'
            'print("Report for " + sys.stdin.read())\n'
            'print("OUTCOME: no claim")\n'
            'print()\n'
            'sys.exit(3)\n',
            stdin='r1')
        self.assertEqual(exit_code, 3)
        self.assertEqual(printed, 'Report for r1\nOUTCOME: no claim\n\n')
        self.assertEqual(
            (self.root / 'runs' / 'r1' / run_record.OUTPUT_NAME).read_text(),
            printed)
        self.assertEqual(runner.final_line(self.root, 'r1'),
                         'OUTCOME: no claim')

    def test_interactive_output_is_not_copied(self):
        exit_code, _ = self._execute('raise SystemExit(0)', headless=False)
        self.assertEqual(exit_code, 0)
        self.assertFalse(
            (self.root / 'runs' / 'r1' / run_record.OUTPUT_NAME).exists())
        self.assertIsNone(runner.final_line(self.root, 'r1'))

    def _assert_does_not_start(self, program, message):
        for headless in ({}, {run_record.HEADLESS_ENV: '1'}):
            with self.subTest(program=program, headless=headless):
                with self.assertRaisesRegex(run_record.AgentNotFoundError,
                                            message):
                    runner.run_subprocess([program], self.root,
                                          dict(self.env, **headless), 'x')

    def test_missing_executable_is_not_found(self):
        self._assert_does_not_start('LoopGT-no-such-agent',
                                    'was not found in PATH')

    def test_file_that_is_not_executable_does_not_start(self):
        program = self.root / 'agent'
        program.write_text('#!/bin/sh\nexit 0\n')
        program.chmod(0o644)
        self._assert_does_not_start(str(program),
                                    'cannot be executed: Permission denied')
        # The same for an agent that is found in PATH.
        self.env['PATH'] = str(self.root)
        self._assert_does_not_start('agent', '`agent` cannot be executed')

    def test_file_that_is_no_program_does_not_start(self):
        program = self.root / 'agent'
        program.write_text('not a program\n')
        program.chmod(0o755)
        self._assert_does_not_start(str(program),
                                    'cannot be executed: Exec format error')

    def test_error_after_the_start_is_not_a_failed_start(self):
        broken = mock.Mock()
        broken.write.side_effect = BrokenPipeError
        with mock.patch.object(sys, 'stdout', broken):
            with self.assertRaises(BrokenPipeError):
                runner.run_subprocess([sys.executable, '-c', 'print(1)'],
                                      self.root,
                                      dict(self.env,
                                           **{run_record.HEADLESS_ENV: '1'}),
                                      None)


class CheckAgainstRefTest(unittest.TestCase):
    """Comparing FROZEN and frozen.lock with a trusted git revision."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        (self.root / 'spec.lean').write_text('def spec := 1\n')
        (self.root / 'FROZEN').write_text('spec.lean\n')
        freeze.lock(self.root)
        self._git('init', '-q')
        self._git('add', '-A')
        self._git('-c', 'user.name=t', '-c', 'user.email=t@example.com',
                  'commit', '-q', '-m', 'baseline')

    def _git(self, *args: str) -> None:
        subprocess.run(['git', *args],
                       cwd=self.root,
                       check=True,
                       capture_output=True)

    def test_check_against_ref_clean_tree(self):
        self.assertEqual(freeze.check_against_ref(self.root, 'HEAD'), [])

    def test_check_against_ref_catches_relock(self):
        (self.root / 'spec.lean').write_text('def spec := 2\n')
        freeze.lock(self.root)
        self.assertEqual(freeze.check(self.root), [])
        self.assertEqual(freeze.check_against_ref(self.root, 'HEAD'),
                         ['frozen.lock: differs from revision HEAD'])

    def test_check_against_ref_unknown_revision(self):
        problems = freeze.check_against_ref(self.root, 'no-such-ref')
        self.assertEqual(len(problems), 2)
        self.assertIn('not found at revision', problems[0])


class ReviewRunTest(fake_repo.TestCase):
    """What a review run records: what it saw, of which kind, and its
    review file at its end."""

    _UNIT = 'toy@worst_ratio'
    _LISTED = 'domains/toy/challenges/worst_ratio/calibration.json'
    _STATEMENTS = ('lean/LoopGT/Domains/Toy/Challenges/WorstRatio/'
                   'Calibration.lean')

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        # The calibration imports the Setup, and the material of a record
        # rests on no draft: the Setup is frozen, since a seal makes a run.
        with (self.root / 'FROZEN').open('a') as frozen:
            frozen.write('domains/toy/domain.json\n'
                         'lean/LoopGT/Domains/Toy/Setup.lean\n'
                         'lean/LoopGT/Domains/Toy/Statements.lean\n')
        freeze.lock(self.root)
        fake_repo.write_challenge(self.root)
        (self.root / self._STATEMENTS).write_text(
            'module\n\npublic import LoopGT.Domains.Toy.Challenges.WorstRatio\n'
            'public import LoopGT.Domains.Toy.Setup\n')

    def _run(self, unit: str | None = None, **options) -> run_record.RunRecord:
        return runner.run(self.root,
                          'setup_reviewer',
                          fake_repo.BACKEND,
                          backends.Settings(),
                          run_record.RunOptions(review_unit=unit, **options),
                          executor=lambda *args: 0,
                          environ={})

    def test_a_review_of_the_content_of_a_challenge(self):
        record = fake_repo.review(self.root, self._UNIT)
        setup = 'lean/LoopGT/Domains/Toy/Setup.lean'
        self.assertEqual(record.review_kind, 'content')
        # The content and the material that exists, and what both import.
        self.assertEqual(sorted(record.reviewed_files), [
            'domains/toy/challenges/worst_ratio.json', self._LISTED,
            'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean',
            self._STATEMENTS
        ])
        self.assertEqual(record.reviewed_imports,
                         {setup: freeze.digest(self.root / setup)})
        self.assertEqual(
            record.review_sha256,
            freeze.digest(self.root / 'domains/toy/challenges/'
                          'worst_ratio_review_agent.md'))
        saved = json.loads(
            (self.root / 'runs' / record.run_id / 'run.json').read_text())
        self.assertEqual(saved['review_sha256'], record.review_sha256)

    def test_a_review_of_a_calibration(self):
        record = fake_repo.review(self.root,
                                  self._UNIT,
                                  review_kind='calibration')
        self.assertEqual(record.review_kind, 'calibration')
        self.assertIn(self._LISTED, record.reviewed_files)
        self.assertEqual(
            record.review_sha256,
            freeze.digest(self.root / 'domains/toy/challenges/worst_ratio/'
                          'calibration_review_agent.md'))
        prompt = (self.root / 'runs' / record.run_id / 'prompt.md').read_text()
        self.assertIn(f'The calibration of `{self._UNIT}`', prompt)
        (self.root / self._LISTED).unlink()
        with self.assertRaisesRegex(run_record.RunRefusedError,
                                    'a review of its calibration needs'):
            self._run(self._UNIT, review_kind='calibration')

    def test_a_review_that_writes_no_file_records_none(self):
        record = self._run(self._UNIT)
        self.assertTrue(record.ok)
        self.assertIsNone(record.review_sha256)
        self.assertIsNotNone(record.reviewed_imports)

    def test_a_run_that_reviews_no_unit_records_none_of_it(self):
        record = runner.run(self.root,
                            'prover',
                            fake_repo.BACKEND,
                            backends.Settings(),
                            executor=lambda *args: 0,
                            environ={})
        self.assertEqual(
            (record.review_kind, record.reviewed_imports, record.review_sha256),
            (None, None, None))

    def test_what_a_review_cannot_be(self):
        cases = (
            ({
                'review_kind': 'calibration'
            }, 'pass --unit'),
            ({
                'unit': 'toy',
                'review_kind': 'calibration'
            }, 'only a challenge does'),
            ({
                'unit': self._UNIT,
                'review_kind': 'guess'
            }, 'not a kind of review'),
        )
        for options, words in cases:
            with self.subTest(words=words):
                with self.assertRaisesRegex(run_record.RunRefusedError, words):
                    self._run(**options)
        self.assertFalse((self.root / 'runs').exists())

    def test_a_unit_whose_imports_a_seal_would_refuse_is_not_reviewed(self):
        (self.root / self._STATEMENTS).write_text(
            'module\n\npublic import '
            'LoopGT.Domains.Toy.Challenges.WorstRatio.Calibration.Helper\n')
        with self.assertRaisesRegex(run_record.RunRefusedError,
                                    'evidence, not content'):
            self._run(self._UNIT)
        self.assertFalse((self.root / 'runs').exists())

    def test_a_calibration_that_imports_a_draft_is_not_reviewed(self):
        fake_repo.write_domain(self.root, name='other')
        statements = self.root / self._STATEMENTS
        statements.write_text('module\n\npublic import '
                              'LoopGT.Domains.Other.Setup\n')
        for kind in ('content', 'calibration'):
            with self.subTest(kind=kind):
                with self.assertRaisesRegex(
                        run_record.RunRefusedError,
                        'its calibration imports other, which is not sealed '
                        'or frozen'):
                    self._run(self._UNIT, review_kind=kind)
        self.assertFalse((self.root / 'runs').exists())


class ProcedureTest(unittest.TestCase):
    """A role's procedure, the prompt of its name, follows its role file."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        for folder in ('roles', 'prompts'):
            (self.root / 'agents' / folder).mkdir(parents=True)
        self.role_file = self.root / 'agents' / 'roles' / 'prover.md'
        self.role_file.write_text(
            '# Role: Prover\n\nProve, as `agents/prompts/prover.md` says.\n')

    def test_compose_prompt_puts_the_procedure_after_the_role_file(self):
        prompts = self.root / 'agents' / 'prompts'
        (prompts / 'prover.md').write_text('# How the Prover works\n\nSteps.\n')
        (prompts / 'other.md').write_text('# Another prompt\n')
        prompt = runner.compose_prompt(self.root, 'prover', 'Close the sorry.')
        self.assertIn(' says.\n\n# How the Prover works\n\nSteps.\n\n# Task\n',
                      prompt)
        self.assertNotIn('Another prompt', prompt)

    def test_a_procedure_that_the_role_file_does_not_name_is_left_out(self):
        # Role files are protected and prompts are not: a prompt of a
        # role's name that a pull request adds must not reach its runs.
        self.role_file.write_text('# Role: Prover\n\nProve things.\n')
        (self.root / 'agents' / 'prompts' /
         'prover.md').write_text('# Slipped in\n')
        prompt = runner.compose_prompt(self.root, 'prover', 'Close the sorry.')
        self.assertNotIn('Slipped in', prompt)
        self.assertIn('Prove things.\n\n# Task\n', prompt)

    def test_the_roles_of_the_repository_name_their_procedures(self):
        root = pathlib.Path(__file__).resolve().parents[2]
        named = []
        for role in runner.list_roles(root):
            procedure = f'{runner.PROCEDURES_DIR}/{role}.md'
            role_file = root / runner.ROLES_DIR / f'{role}.md'
            if f'`{procedure}`' in role_file.read_text('utf-8'):
                named.append(role)
                self.assertTrue((root / procedure).is_file(), procedure)
            else:
                # A prompt of the role's name would reach no run.
                self.assertFalse((root / procedure).exists(), procedure)
        self.assertEqual(named, [
            'explorer', 'modeler', 'orchestrator', 'prover', 'researcher',
            'solver', 'writer'
        ])


if __name__ == '__main__':
    unittest.main()
