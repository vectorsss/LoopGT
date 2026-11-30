"""Tests for agent_guard: what stops a headless agent while it runs."""

import contextlib
import dataclasses
import io
import json
import os
import pathlib
import sys
import tempfile
import time
import unittest

from loopgt.launcher import agent_guard
from loopgt.launcher import command_line
from loopgt.launcher import run_record
from loopgt.launcher import runner

_LINE = '[Sonar] Resolved active tags:'
_AUTO = '[jetski_mode_auto '
# A fake agent: helpers to write its log and to print agy's events.
_AGENT = ('import json, pathlib, sys, time\n'
          'def log(text):\n'
          '    with open("runs/r1/agent.log", "a") as file:\n'
          '        file.write(text + "\\n")\n'
          'def step(kind, state="DONE"):\n'
          '    print(json.dumps({"event": "step_update", "step_update": {\n'
          '        "step_index": 0, "step_type": kind, "state": state}}),\n'
          '        flush=True)\n'
          'def went_on():\n'
          '    pathlib.Path("went-on").write_text("x")\n')
_TAGS = ('I1128 07:15:43.174284 611 monitoring.go:476] [Sonar] Resolved active '
         'tags: [jetski_mode_{} policy_guardian sonar_skip_tags]')


class GuardTest(unittest.TestCase):
    """The checks of a headless run, applied by ``runner.run_subprocess``."""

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
        self.env.update({
            run_record.RUN_DIR_ENV: 'runs/r1',
            run_record.HEADLESS_ENV: '1',
            run_record.REPORT_ENV: 'antigravity-stream-json',
        })
        self.errors = io.StringIO()

    def _run(self, code, texts=(), log=False):
        """Runs a fake agent with the given checks; returns its exit code."""
        self.env[agent_guard.ENV] = json.dumps({
            'texts': list(texts),
            'log': 'runs/r1/agent.log' if log else None,
            'line': _LINE if log else None,
            'text': _AUTO if log else None,
        })
        with contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(self.errors):
            return runner.run_subprocess([sys.executable, '-c', _AGENT + code],
                                         self.root, self.env, None)

    def _assert_stopped(self, code, reason, **checks):
        started = time.monotonic()
        with self.assertRaises(run_record.AgentStoppedError) as stopped:
            self._run(code, **checks)
        self.assertLess(time.monotonic() - started, 20)
        self.assertFalse((self.root / 'went-on').exists())
        self.assertEqual(stopped.exception.reason, reason)
        self.assertNotEqual(stopped.exception.exit_code, 0)
        self.assertIn(f'stopped the agent: {reason}', self.errors.getvalue())

    def test_a_printed_text_stops_the_agent(self):
        self._assert_stopped(
            'print("starting", file=sys.stderr, flush=True)\n'
            'print("warning: --mode auto is not available for this account",'
            ' file=sys.stderr, flush=True)\n'
            'time.sleep(30)\n'
            'went_on()\n',
            'it printed: warning: --mode auto is not available for this '
            'account',
            texts=['auto is not available'])
        self.assertTrue(self.errors.getvalue().startswith('starting\nwarning'))

    def test_other_lines_do_not_stop_and_the_agent_never_sees_the_checks(self):
        exit_code = self._run(
            'print("a notice", file=sys.stderr)\n'
            f'print({agent_guard.ENV!r} in __import__("os").environ, '
            'file=sys.stderr)\n',
            texts=['auto is not available'])
        self.assertEqual(exit_code, 0)
        self.assertEqual(self.errors.getvalue(), 'a notice\nFalse\n')

    def test_a_log_that_shows_auto_mode_lets_the_agent_go_on(self):
        exit_code = self._run(
            'step("user_input")\n'
            # The mode is logged after the prompt: that is not too late.
            'time.sleep(0.2)\n'
            f'log({_TAGS.format("auto")!r})\n'
            'step("agent_response", "ACTIVE")\n'
            'step("tool", "ACTIVE")\n'
            # A later line, such as a subagent's, does not count.
            f'log({_TAGS.format("default")!r})\n'
            'time.sleep(0.3)\n'
            'went_on()\n',
            log=True)
        self.assertEqual(exit_code, 0)
        self.assertTrue((self.root / 'went-on').exists())

    def test_another_mode_stops_the_agent_as_soon_as_it_is_logged(self):
        # Before the agent's first step: no step comes at all.
        self._assert_stopped(
            'step("user_input")\n'
            f'log({_TAGS.format("default")!r})\n'
            'time.sleep(30)\n'
            'went_on()\n',
            f'its log, agent.log, shows another mode than "{_AUTO}": '
            f'{_TAGS.format("default")}',
            log=True)

    def test_a_line_that_is_not_logged_stops_the_agent_at_its_first_step(self):
        # As when a later version no longer logs the line.
        self._assert_stopped(
            'log("I1128 07:15:43.1 1 server.go:1883] Sending user message")\n'
            'step("user_input")\n'
            'step("agent_response", "ACTIVE")\n'
            'time.sleep(30)\n'
            'went_on()\n',
            f'its log, agent.log, had no line with "{_LINE}" before its '
            'first step',
            log=True)

    def test_a_run_without_a_step_is_checked_when_it_ends(self):
        with self.assertRaises(run_record.AgentStoppedError) as stopped:
            self._run('step("user_input")\n', log=True)
        self.assertEqual(stopped.exception.exit_code, 0)
        self.assertIn('had no line with', stopped.exception.reason)

    def test_encode_carries_only_the_checks_of_a_run(self):
        bare = command_line.Invocation(argv=('a',),
                                       env={},
                                       stdin=None,
                                       secret_names=frozenset())
        self.assertIsNone(agent_guard.encode(bare))
        invocation = dataclasses.replace(bare,
                                         stop_if_printed=('x',),
                                         log_file='runs/r1/agent.log',
                                         log_line='y',
                                         log_must_show='z')
        guard = agent_guard.Guard.take(
            {agent_guard.ENV: agent_guard.encode(invocation)}, self.root)
        self.assertEqual(
            (guard.texts, guard.log, guard.line, guard.text),
            (('x',), self.root / 'runs' / 'r1' / 'agent.log', 'y', 'z'))


if __name__ == '__main__':
    unittest.main()
