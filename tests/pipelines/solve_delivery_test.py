"""Tests for loopgt.pipelines.solve_delivery: what a delivered solution
carries of how it was made.

The runs' records are in a temporary ``runs/``; ``auto_solve_test`` and
``paper_solve_test`` deliver solutions with it through the pipelines and the
gate.
"""

import json
import pathlib
import tempfile
import unittest

from loopgt.pipelines import solve
from loopgt.pipelines import solve_delivery
from loopgt.records import searched
from loopgt.records import unit_runs
from tests.records import unit_runs_test

UNIT = 'toy@worst_ratio'
LOWER = 'worst_ratio_lower_17_over_12'
UPPER = 'worst_ratio_upper_2'
PLANNER = '20261205T090000Z-researcher-claude-code-0a0a'
ADVISOR = '20261205T085000Z-researcher-claude-code-5e5e'
LATE_ADVISOR = '20261205T120000Z-researcher-claude-code-6f6f'
FIRST = '20261205T100000Z-solver-claude-code-1a1a'
SECOND = '20261205T100000Z-solver-claude-code-2b2b'
THIRD = '20261205T110000Z-solver-claude-code-3c3c'
HELPER = '20261205T101500Z-explorer-claude-code-4d4d'
SEARCH = '20261205T113000Z-reviewer-claude-code-7a7a'
LATE_SEARCH = '20261205T114000Z-reviewer-claude-code-8b8b'


def _attempt(run_id: str, side: str, said: str = 'none', number: int = 1):
    return {
        'side': side,
        'run_id': run_id,
        'base': 'b' * 40,
        'round': number,
        'searched': said,
    }


def _best(run_id: str, side: str, claim: str) -> dict:
    return {'side': side, 'claim': claim, 'run_id': run_id}


class _TestCase(unittest.TestCase):
    """A root whose ``runs/`` holds the records of runs."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)

    def run_of(self, run_id: str, **fields) -> None:
        """Writes the files of a run, as the launcher leaves them."""
        folder = self.root / 'runs' / run_id
        folder.mkdir(parents=True)
        (folder / 'run.json').write_text(
            json.dumps(unit_runs_test.run_record(run_id, **fields)))
        (folder / 'prompt.md').write_text('Solve the challenge.\n')
        (folder / 'output.txt').write_text('Done.\n')

    def outcome(self, best, attempts, plans=(), advice=(), searches=()):
        """What the scheduler found, as far as a delivery reads it."""
        return solve.SolveOutcome(challenge=UNIT,
                                  best=best,
                                  attempts=tuple(attempts),
                                  crossing='',
                                  run_ids=(),
                                  plans=tuple(plans),
                                  advice=tuple(advice),
                                  searches=tuple(searches))


class CarriedTest(_TestCase):
    """Which run goes with which solution."""

    def test_each_direction_takes_its_runs_and_what_they_started(self):
        for run_id in (FIRST, SECOND):
            self.run_of(run_id)
        self.run_of(HELPER, parent_run=SECOND)
        found = solve_delivery.carried(
            self.root,
            self.outcome(
                {
                    'lower': _best(FIRST, 'lower', LOWER),
                    'upper': _best(SECOND, 'upper', UPPER)
                }, [
                    _attempt(FIRST, 'lower'),
                    _attempt(SECOND, 'upper', 'n <= 6; exhaustive; none')
                ]), [])
        self.assertEqual(list(found), ['lower', 'upper'])
        self.assertEqual(found['lower'].runs, (FIRST,))
        self.assertEqual(found['lower'].searched, ())
        self.assertEqual(found['upper'].runs, (SECOND, HELPER))
        self.assertEqual(found['upper'].taken, (SECOND,))
        self.assertEqual(found['upper'].searched, (searched.entry(
            UNIT, 'upper', SECOND, 'n <= 6; exhaustive; none'),))

    def test_the_first_solution_takes_the_directions_without_one(self):
        for run_id in (PLANNER, FIRST, SECOND, THIRD):
            self.run_of(run_id)
        attempts = [
            _attempt(FIRST, 'lower', 'three players; by hand; none'),
            _attempt(SECOND, 'upper'),
            _attempt(THIRD, 'upper', number=2)
        ]
        plans = [{'base': 'b' * 40, 'round': 1, 'run_id': PLANNER}]
        found = solve_delivery.carried(
            self.root,
            self.outcome({'upper': _best(THIRD, 'upper', UPPER)}, attempts,
                         plans), [])
        # The planner of a round first, then the attempts in their order.
        self.assertEqual(found['upper'].runs, (PLANNER, FIRST, SECOND, THIRD))
        self.assertEqual(found['upper'].taken, (FIRST, SECOND, THIRD, PLANNER))
        self.assertEqual([entry['run_id'] for entry in found['upper'].searched],
                         [FIRST])
        # A run is delivered once.
        again = solve_delivery.carried(
            self.root,
            self.outcome({'upper': _best(THIRD, 'upper', UPPER)}, attempts,
                         plans), [FIRST, PLANNER])
        self.assertEqual(again['upper'].runs, (SECOND, THIRD))
        self.assertEqual(again['upper'].searched, ())

    def test_an_advisor_goes_with_the_solution_of_its_round(self):
        for run_id in (ADVISOR, LATE_ADVISOR, PLANNER, FIRST, THIRD):
            self.run_of(run_id)
        self.run_of(HELPER, parent_run=ADVISOR)
        attempts = [
            _attempt(FIRST, 'upper'),
            _attempt(THIRD, 'upper', number=2)
        ]
        base = 'b' * 40
        plans = [{'base': base, 'round': 2, 'run_id': PLANNER}]
        # The Advisor of the second round, whose advice was not used, and
        # the one of a third round that has no attempt.
        advice = [{
            'base': base,
            'round': 2,
            'run_id': ADVISOR,
            'notes': None
        }, {
            'base': base,
            'round': 3,
            'run_id': LATE_ADVISOR,
            'notes': ['Commit early.']
        }]
        found = solve_delivery.carried(
            self.root,
            self.outcome({'upper': _best(THIRD, 'upper', UPPER)}, attempts,
                         plans, advice), [])
        # The Advisor first, then the planner, then the attempts; what the
        # Advisor started comes with it.
        self.assertEqual(found['upper'].runs,
                         (ADVISOR, PLANNER, FIRST, THIRD, HELPER))
        self.assertEqual(found['upper'].taken, (FIRST, THIRD, ADVISOR, PLANNER))
        # The run of a round that delivers nothing is not published.
        self.assertNotIn(LATE_ADVISOR, found['upper'].runs)

    def test_a_search_that_ended_the_task_goes_with_the_first_solution(self):
        base = 'b' * 40
        for run_id in (FIRST, SEARCH, LATE_SEARCH):
            self.run_of(run_id)
        attempts = [_attempt(FIRST, 'upper')]
        best = {'upper': _best(FIRST, 'upper', UPPER)}

        def search(run_id, conclusion):
            return {
                'base': base,
                'round': 2,
                'run_id': run_id,
                'conclusion': conclusion
            }

        # After the one round, a search found the question answered in
        # print, and the task stopped there.
        found = solve_delivery.carried(
            self.root,
            self.outcome(best, attempts, searches=[search(SEARCH, 'answered')]),
            [])
        self.assertEqual(found['upper'].runs, (SEARCH, FIRST))
        # A search that stopped nothing waits for its round, as the run of
        # an Advisor does.
        found = solve_delivery.carried(
            self.root,
            self.outcome(best,
                         attempts,
                         searches=[search(LATE_SEARCH, 'technique')]), [])
        self.assertEqual(found['upper'].runs, (FIRST,))

    def test_a_run_that_a_record_cannot_keep_is_left_out(self):
        self.run_of(FIRST)
        self.run_of(SECOND, status='voided')
        found = solve_delivery.carried(
            self.root,
            self.outcome({'lower': _best(FIRST, 'lower', LOWER)}, [
                _attempt(FIRST, 'lower'),
                _attempt(SECOND, 'lower', 'four players; by hand; none'),
                _attempt(THIRD, 'lower')
            ]), [])['lower']
        self.assertEqual(found.runs, (FIRST,))
        self.assertIn('its status is voided', found.left_out[SECOND])
        self.assertIn('its record is not in runs/', found.left_out[THIRD])
        # What a run left out searched stays out too, and it is not
        # delivered again.
        self.assertEqual(found.searched, ())
        self.assertEqual(found.taken, (FIRST, SECOND, THIRD))

    def test_why_a_run_is_left_out(self):
        record = json.loads(json.dumps(unit_runs_test.run_record(HELPER)))
        self.assertEqual(solve_delivery.left_out(record), '')
        self.assertIn('its status is voided',
                      solve_delivery.left_out({
                          **record, 'status': 'voided'
                      }))
        self.assertIn('not recorded with effort',
                      solve_delivery.left_out({
                          **record, 'effort': None
                      }))
        self.assertIn('its record is not in runs/', solve_delivery.left_out({}))


class WriteTest(_TestCase):
    """What is written beside a solution's result."""

    def setUp(self):
        super().setUp()
        (self.root / 'results' / LOWER).mkdir(parents=True)

    def test_the_record_the_published_files_and_what_was_searched(self):
        self.run_of(FIRST)
        said = searched.entry(UNIT, 'lower', FIRST, 'n <= 6; exhaustive; none')
        found = solve_delivery.Carried(runs=(FIRST,),
                                       searched=(said,),
                                       taken=(FIRST,))
        # As a pipeline keeps it in its state between two runs.
        found = solve_delivery.load(json.loads(json.dumps(found.dump())))
        self.assertEqual(solve_delivery.write(self.root, LOWER, found),
                         f'results/{LOWER}')
        result = self.root / 'results' / LOWER
        self.assertEqual(
            unit_runs.ids(unit_runs.load(result / unit_runs.FILE_NAME)),
            {FIRST})
        self.assertEqual(
            sorted(file.name for file in (result / 'runs' / FIRST).iterdir()),
            ['output.txt', 'prompt.md', 'run.json'])
        self.assertEqual(
            searched.parse((result / searched.FILE_NAME).read_text()), [said])
        # Written again, nothing changes.
        before = (result / unit_runs.FILE_NAME).read_text()
        solve_delivery.write(self.root, LOWER, found)
        self.assertEqual((result / unit_runs.FILE_NAME).read_text(), before)

    def test_a_run_that_is_gone_takes_what_it_searched_along(self):
        self.run_of(FIRST)
        found = solve_delivery.Carried(runs=(FIRST, SECOND),
                                       searched=(searched.entry(
                                           UNIT, 'lower', SECOND,
                                           'n <= 6; none'),))
        solve_delivery.write(self.root, LOWER, found)
        result = self.root / 'results' / LOWER
        self.assertEqual(
            unit_runs.ids(unit_runs.load(result / unit_runs.FILE_NAME)),
            {FIRST})
        self.assertFalse((result / searched.FILE_NAME).exists())

    def test_a_state_without_it_carries_nothing(self):
        for found in (None, {}, 'carried'):
            self.assertEqual(solve_delivery.load(found),
                             solve_delivery.Carried())
        solve_delivery.write(self.root, LOWER, solve_delivery.Carried())
        self.assertEqual(list((self.root / 'results' / LOWER).iterdir()), [])


class DeliveredTest(_TestCase):
    """The runs that the attempts' file names as delivered."""

    def test_runs_are_noted_once_in_the_attempts_file(self):
        self.assertEqual(solve_delivery.delivered(self.root, UNIT), [])
        # Without the scheduler's file there is nothing to note them in.
        solve_delivery.note_delivered(self.root, UNIT, [FIRST])
        self.assertEqual(solve_delivery.delivered(self.root, UNIT), [])
        path = solve.state_path(self.root, UNIT)
        path.parent.mkdir(parents=True)
        path.write_text(json.dumps({'challenge': UNIT, 'attempts': []}))
        solve_delivery.note_delivered(self.root, UNIT, [FIRST])
        solve_delivery.note_delivered(self.root, UNIT, [FIRST, SECOND])
        self.assertEqual(solve_delivery.delivered(self.root, UNIT),
                         [FIRST, SECOND])
        self.assertEqual(json.loads(path.read_text())['attempts'], [])


if __name__ == '__main__':
    unittest.main()
