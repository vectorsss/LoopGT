"""Tests for loopgt.launcher.usage_limits."""

import datetime
import json
import unittest

from loopgt.launcher import usage_limits
from tests import fake_repo

_UTC = datetime.timezone.utc
_END = datetime.datetime(2026, 12, 4, 0, 58, 24, tzinfo=_UTC)
# A line of agy 1.5.23's log, as a run that reached its quota wrote it.
_AGY_LINE = (
    'E1204 03:58:23.176631     332 errorreport.go:282] generating and '
    'executing: transport error (ResourceExhausted, HTTP 429): Individual '
    'quota reached. Please upgrade your subscription to increase your '
    'limits. Resets in 4h9m25s.: RESOURCE_EXHAUSTED (code 429)\n')


def _rate_limit(status: str, resets: int, **windows) -> dict:
    return {
        'type': 'rate_limit_event',
        'rate_limit_info': {
            'status': status,
            'resetsAt': resets,
            'rateLimitType': 'seven_day',
            'unifiedWindows': {
                name: {
                    'status': window[0],
                    'resetsAt': window[1]
                } for name, window in windows.items()
            }
        }
    }


class _RunsTestCase(fake_repo.TestCase):
    """A repository root with a ``runs/`` directory."""

    def write_run(self,
                  run_id: str,
                  status: str = 'failed',
                  backend: str = 'claude-code',
                  started: datetime.datetime = _END -
                  datetime.timedelta(minutes=10),
                  finished: datetime.datetime | None = _END,
                  events: list | None = None,
                  log: str = '',
                  output: str = '') -> str:
        """Writes a run's directory: its record and what the agent left."""
        folder = self.root / 'runs' / run_id
        folder.mkdir(parents=True)
        (folder / 'run.json').write_text(
            json.dumps({
                'run_id': run_id,
                'status': status,
                'backend': backend,
                'started': started.isoformat(timespec='seconds'),
                'finished': finished and finished.isoformat(timespec='seconds')
            }))
        if events is not None:
            (folder / 'events.jsonl').write_text(''.join(
                json.dumps(event) + '\n' for event in events))
        if log:
            (folder / 'agent.log').write_text(log)
        if output:
            (folder / 'output.txt').write_text(output)
        return run_id


class FindTest(_RunsTestCase):
    """The evidence of each backend."""

    def test_claude_codes_rate_limit_event(self):
        five_hours = 1796400000
        self.write_run('r1',
                       events=[
                           _rate_limit('allowed', 1796436000),
                           _rate_limit('rejected',
                                       1796436000,
                                       five_hour=('rejected', five_hours),
                                       seven_day=('allowed', 1796436000))
                       ])
        found = usage_limits.find(self.root, 'r1')
        self.assertEqual(found.backend, 'claude-code')
        self.assertEqual(found.until,
                         datetime.datetime.fromtimestamp(five_hours, _UTC))
        self.assertIn('"rejected"', found.evidence)

    def test_claude_codes_error_result(self):
        self.write_run('r1',
                       events=[
                           _rate_limit('allowed', 1796436000), {
                               'type': 'result',
                               'is_error': True,
                               'result': 'Claude AI usage limit reached|'
                                         '1796400000'
                           }
                       ])
        found = usage_limits.find(self.root, 'r1')
        self.assertEqual(found.until,
                         datetime.datetime.fromtimestamp(1796400000, _UTC))

    def test_what_claude_codes_tools_read_is_no_evidence(self):
        self.write_run('r1',
                       events=[
                           _rate_limit('allowed', 1796436000), {
                               'type': 'user',
                               'text': 'the API returned: rate limit reached'
                           }
                       ])
        self.assertIsNone(usage_limits.find(self.root, 'r1'))

    def test_agys_log(self):
        self.write_run('r1',
                       backend='antigravity',
                       log='I1204 ok\n' + _AGY_LINE)
        found = usage_limits.find(self.root, 'r1')
        self.assertEqual(
            found.until,
            _END + datetime.timedelta(hours=4, minutes=9, seconds=25))
        self.assertIn('agent.log: ', found.evidence)
        self.assertIn('quota reached', found.evidence)

    def test_another_agents_words(self):
        self.write_run('r1',
                       backend='codex',
                       output='Working.\nYou\'ve hit your usage limit. Try '
                       'again in 1 day 2 hours 5 minutes.\n')
        self.assertEqual(
            usage_limits.find(self.root, 'r1').until,
            _END + datetime.timedelta(days=1, hours=2, minutes=5))

    def test_a_limit_with_no_reset_has_none(self):
        self.write_run('r1', backend='codex', output='Usage limit reached.\n')
        found = usage_limits.find(self.root, 'r1')
        self.assertIsNotNone(found)
        self.assertIsNone(found.until)

    def test_only_a_failed_run_stopped_on_a_limit(self):
        self.write_run('r1', status='completed', log=_AGY_LINE)
        self.write_run('r2', output='The proof does not build.\n')
        self.assertIsNone(usage_limits.find(self.root, 'r1'))
        self.assertIsNone(usage_limits.find(self.root, 'r2'))
        self.assertIsNone(usage_limits.find(self.root, 'missing'))


class LastOfTest(_RunsTestCase):
    """The last runs of a command decide."""

    def test_the_last_new_run_to_end(self):
        self.write_run('old',
                       log=_AGY_LINE,
                       finished=_END - datetime.timedelta(hours=1))
        before = usage_limits.run_ids(self.root)
        self.assertEqual(before, frozenset({'old'}))
        self.assertIsNone(usage_limits.last_of(self.root, before))
        self.write_run('first',
                       status='completed',
                       finished=_END - datetime.timedelta(minutes=30))
        self.write_run('second', log=_AGY_LINE)
        self.assertEqual(
            usage_limits.last_of(self.root, before).run_id, 'second')

    def test_a_limit_followed_by_another_run_is_not_the_end(self):
        before = usage_limits.run_ids(self.root)
        self.write_run('limited',
                       log=_AGY_LINE,
                       finished=_END - datetime.timedelta(minutes=5))
        self.write_run('later', output='The proof does not build.\n')
        self.assertIsNone(usage_limits.last_of(self.root, before))

    def test_runs_that_end_together_count_alike(self):
        # Solvers in parallel may end in the same second.
        before = usage_limits.run_ids(self.root)
        self.write_run('a-limited', log=_AGY_LINE)
        self.write_run('b-completed', status='completed')
        self.assertEqual(
            usage_limits.last_of(self.root, before).run_id, 'a-limited')


if __name__ == '__main__':
    unittest.main()
