"""Tests for loopgt.pipelines.limit_wait."""

import datetime
import pathlib
import unittest

from loopgt.core import seal
from loopgt.launcher import usage_limits
from loopgt.pipelines import limit_wait
from loopgt.pipelines import pipeline
from loopgt.pipelines import setup
from tests import fake_repo
from tests.pipelines import pipeline_test

_UTC = datetime.timezone.utc
_NOW = datetime.datetime(2026, 12, 5, 2, 0, tzinfo=_UTC)


class _Script:
    """A command, a clock, a sleep and the limits that its runs hit."""

    def __init__(self, results, limits):
        self.results = list(results)
        self.limits = list(limits)
        self.now = _NOW
        self.slept = []
        self.lines = []
        self.attempts = 0
        self.sessions = []

    def attempt(self, session):
        """Runs the command once: returns or raises its next result."""
        self.attempts += 1
        self.sessions.append(session)
        found = self.results.pop(0)
        if isinstance(found, Exception):
            raise found
        return found

    def sleep(self, seconds):
        """Waits, as far as the clock knows."""
        self.slept.append(seconds)
        self.now += datetime.timedelta(seconds=seconds)

    def find(self, root, since):
        """Returns the limit of the last run of the command."""
        del root, since  # Unused.
        return self.limits.pop(0)

    def run(self, hours=limit_wait.DEFAULT_HOURS):
        """Runs the command with the flag."""
        return limit_wait.run(self.attempt,
                              pathlib.Path('.'),
                              hours,
                              log=self.lines.append,
                              sleep=self.sleep,
                              clock=lambda: self.now,
                              find=self.find)


def _limit(until: datetime.datetime | None) -> usage_limits.Limit:
    return usage_limits.Limit('r1', 'antigravity', until, 'agent.log: quota')


class RunTest(unittest.TestCase):
    """Waiting out a usage limit, and only one."""

    def test_without_the_flag_it_runs_once(self):
        script = _Script([1], [])
        self.assertEqual(script.run(hours=None), 1)
        self.assertEqual(script.attempts, 1)

    def test_a_command_with_no_limit_ends_as_it_ends(self):
        self.assertEqual(_Script([0], [None]).run(), 0)
        with self.assertRaisesRegex(pipeline.PipelineError, 'stopped'):
            _Script([pipeline.PipelineError('stopped')], [None]).run()

    def test_it_waits_until_the_reset_and_runs_again(self):
        reset = _NOW + datetime.timedelta(hours=4, minutes=9)
        script = _Script([pipeline.PipelineError('failed'), 0],
                         [_limit(reset), None])
        self.assertEqual(script.run(), 0)
        self.assertEqual(script.attempts, 2)
        self.assertEqual(script.slept, [(4 * 60 + 11) * 60])
        self.assertIn(
            'stopped on its usage limit (agent.log: quota); '
            'waiting until', script.lines[0])

    def test_a_reset_with_no_time_waits_half_an_hour(self):
        script = _Script([1, 1, 0], [_limit(None), _limit(None), None])
        self.assertEqual(script.run(), 0)
        self.assertEqual(script.slept, [32 * 60, 32 * 60])
        self.assertIn('as no evidence says when it resets', script.lines[0])

    def test_a_reset_in_the_past_waits_the_margin(self):
        script = _Script([1, 0],
                         [_limit(_NOW - datetime.timedelta(hours=1)), None])
        script.run()
        self.assertEqual(script.slept, [120])

    def test_it_stops_before_waiting_past_the_hours_allowed(self):
        days = _limit(_NOW + datetime.timedelta(days=3))
        script = _Script([3], [days])
        self.assertEqual(script.run(), 3)
        self.assertEqual(script.slept, [])
        self.assertIn('would pass the 12.0 h that --wait-on-limit allows',
                      script.lines[0])
        script = _Script([pipeline.PipelineError('failed')], [days])
        with self.assertRaisesRegex(pipeline.PipelineError, 'failed'):
            script.run()

    def test_the_waits_add_up(self):
        three_hours = datetime.timedelta(hours=3)
        script = _Script([1, 1, 1], [
            _limit(_NOW + three_hours),
            _limit(_NOW + 2 * three_hours + datetime.timedelta(minutes=2)),
            _limit(_NOW + 3 * three_hours + datetime.timedelta(minutes=4))
        ])
        self.assertEqual(script.run(hours=7), 1)
        self.assertEqual(len(script.slept), 2)
        self.assertEqual(script.attempts, 3)

    def test_the_attempts_share_one_session(self):
        script = _Script([1, 0], [_limit(None), None])
        script.run()
        self.assertEqual(len(script.sessions), 2)
        self.assertIs(script.sessions[0], script.sessions[1])
        self.assertIsInstance(script.sessions[0], pipeline.Session)
        script = _Script([0], [])
        script.run(hours=None)
        self.assertIsInstance(script.sessions[0], pipeline.Session)

    def test_an_attempt_that_an_agent_stopped_is_the_last(self):
        # The agent moved HEAD, and wrote a usage limit where the command
        # reads one: the command does not run again.
        script = _Script([pipeline.PipelineError('HEAD moved'), 0],
                         [_limit(None), None])

        def attempt(session):
            session.moved = 'HEAD moved'
            return script.attempt(session)

        with self.assertRaisesRegex(pipeline.PipelineError, 'HEAD moved'):
            limit_wait.run(attempt,
                           pathlib.Path('.'),
                           limit_wait.DEFAULT_HOURS,
                           log=script.lines.append,
                           sleep=script.sleep,
                           clock=lambda: script.now,
                           find=script.find)
        self.assertEqual((script.attempts, script.slept), (1, []))


class SetupOnALimitTest(fake_repo.TestCase):
    """auto-setup whose Setup Reviewer stops on its quota, then goes on."""

    def test_the_review_runs_again_once_the_quota_resets(self):
        agents = pipeline_test.ScriptedAgents(['APPROVE'])
        reviews = []

        def executor(argv, cwd, env, stdin):
            if env['LOOPGT_ROLE'] == 'setup_reviewer' and not reviews:
                reviews.append(env['LOOPGT_RUN_DIR'])
                (cwd / env['LOOPGT_RUN_DIR'] / 'agent.log').write_text(
                    'E1204 03:58:23 errorreport.go:282] transport error '
                    '(ResourceExhausted, HTTP 429): Individual quota reached. '
                    'Resets in 1h30m0s.: RESOURCE_EXHAUSTED (code 429)\n')
                return 3
            return agents(argv, cwd, env, stdin)

        slept, lines = [], []
        outcome = limit_wait.run(lambda session: setup.auto_setup(
            self.root,
            'toy',
            'papers/toy.pdf',
            environ=fake_repo.ENVIRON,
            executor=executor,
            build_runner=fake_repo.lean_from_proved_file,
            git_runner=fake_repo.git_runner,
            log=lambda message: None,
            session=session),
                                 self.root,
                                 limit_wait.DEFAULT_HOURS,
                                 log=lines.append,
                                 sleep=slept.append)
        self.assertTrue(outcome.sealed)
        self.assertEqual(seal.level(self.root, 'toy'), seal.AGENT)
        # The Modeler ran once; the review stopped on the quota, and ran
        # again after the wait.
        self.assertEqual(agents.roles, ['modeler', 'setup_reviewer'])
        self.assertEqual(len(slept), 1)
        self.assertGreater(slept[0], 85 * 60)
        self.assertLessEqual(slept[0], 92 * 60)
        self.assertIn('stopped on its usage limit (agent.log: quota reached',
                      lines[0])


if __name__ == '__main__':
    unittest.main()
