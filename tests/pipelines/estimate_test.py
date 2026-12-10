"""Tests for loopgt.pipelines.estimate."""

import json
import unittest
from unittest import mock

from loopgt.core import seal
from loopgt.pipelines import estimate
from loopgt.pipelines import paper
from loopgt.pipelines import paper_record
from loopgt.pipelines import pipeline
from loopgt.pipelines import solve
from tests import fake_repo


def _run(stage, tokens, minutes, role='modeler'):
    return {
        'stage': stage,
        'entry': {
            'role': role,
            'tokens': {
                'output_tokens': tokens // 5
            },
            'started': '2026-12-01T10:00:00+00:00',
            'finished': f'2026-12-01T10:{minutes:02d}:00+00:00'
        }
    }


def _record(recorded, runs, **options):
    return {
        'domain': 'toy',
        'recorded': recorded,
        'options': options,
        'runs': runs
    }


class EstimateTest(fake_repo.TestCase):
    """Prices from records, and the plan of a paper."""

    def setUp(self):
        super().setUp()
        folder = self.root / 'domains' / 'toy' / 'paper_runs'
        folder.mkdir(parents=True)
        older = _record('2026-12-01T00:00:00+00:00', [
            _run('setup toy', 1000, 10),
            _run('challenge toy@a', 100, 2),
            _run('challenge toy@b', 300, 4),
        ])
        newer = _record('2026-12-02T00:00:00+00:00', [
            _run('challenge toy@c', 2000, 20),
            _run('challenge toy@c', 1000, 10),
            _run('solve toy@c', 600, 6, role='solver'),
            _run('solve toy@c', 200, 2, role='prover'),
            _run('solve toy:c_lower_1', 400, 4, role='solver'),
            _run('research toy:x', 500, 30),
        ],
                        solvers=2,
                        solve_rounds=2)
        (folder / 'toy-1201-0000.json').write_text(json.dumps(older))
        (folder / 'toy-1202-0000.json').write_text(json.dumps(newer))

    def test_the_latest_record_of_a_kind_prices_it(self):
        found = estimate.averages(self.root)
        # The newer record has the challenges: one stage of two runs.
        self.assertEqual(found['challenge'],
                         estimate.Average(stages=1, tokens=3000, minutes=30))
        # The older one alone has the Setup.
        self.assertEqual(found['setup'].tokens, 1000)
        # The Solvers are priced by the run: two Solvers' runs on record,
        # one of them with a run that it started.
        self.assertEqual(found['solve'],
                         estimate.Average(stages=2, tokens=600, minutes=6))
        self.assertNotIn('survey', found)

    def test_a_new_domain_runs_every_stage(self):
        options = paper.PaperOptions(source='x.pdf',
                                     challenges=1,
                                     auto_solve=True,
                                     solvers=2,
                                     solve_rounds=1,
                                     candidates=0)
        rows = {
            row.kind: row for row in estimate.plan(self.root, 'new', options)
        }
        self.assertEqual([rows[kind].count for kind in estimate.KINDS],
                         [1, 1, 1, 1, 2, 0])
        self.assertEqual(rows['challenge'].tokens, 3000)
        # Two Solvers at once: the time of one.
        self.assertEqual(rows['solve'].tokens, 1200)
        self.assertEqual(rows['solve'].minutes, 6)
        self.assertIsNone(rows['survey'].tokens)
        self.assertIn('the survey is still to come: 2', rows['challenge'].note)
        text = estimate.render(list(rows.values()), 'new')
        self.assertIn('| survey | 1 | no record | no record |', text)
        self.assertIn('Total: about', text)

    def test_a_round_has_a_solver_for_each_direction_at_least(self):
        (self.root / 'domains' / 'toy' / 'frontier.md').write_text('listed\n')

        def level(root, unit):
            del root  # Unused.
            return seal.AGENT if unit in ('toy', 'toy@a') else seal.DRAFT

        # One Solver at once, and no challenge of the toy domain can be
        # read: each counts as one of two directions.
        with mock.patch.object(paper_record,
                               'open_questions',
                               return_value=['a', 'b', 'c']), \
                mock.patch.object(seal, 'level', side_effect=level), \
                mock.patch.object(estimate.domains, 'list_names',
                                  return_value=['toy']):
            rows = estimate.plan(
                self.root, 'toy',
                paper.PaperOptions(challenges=2,
                                   auto_solve=True,
                                   solvers=1,
                                   solve_rounds=3,
                                   until=paper.SOLVE))
        # The sealed challenge and the one to come, two runs a round each.
        self.assertEqual((rows[-1].kind, rows[-1].count), ('solve', 12))
        self.assertIn('2 challenges, 1 Solvers at once', rows[-1].note)

    def test_a_listed_domain_counts_its_open_questions(self):
        (self.root / 'domains' / 'toy' / 'frontier.md').write_text('listed\n')
        sealed = {'toy@a'}

        def level(root, unit):
            del root  # Unused.
            return seal.AGENT if unit in sealed or unit == 'toy' else seal.DRAFT

        with mock.patch.object(paper_record,
                               'open_questions',
                               return_value=['a', 'b', 'c', 'd']), \
                mock.patch.object(seal, 'level', side_effect=level), \
                mock.patch.object(estimate.domains, 'list_names',
                                  return_value=['toy']):
            rows = estimate.plan(
                self.root, 'toy',
                paper.PaperOptions(challenges=3, until=paper.CHALLENGES))
        self.assertEqual([(row.kind, row.count) for row in rows],
                         [('setup', 0), ('calibrate', 0), ('survey', 0),
                          ('challenge', 2)])
        self.assertIn('3 open questions without', rows[-1].note)

    def test_a_question_with_no_statement_yet_is_not_counted(self):
        (self.root / 'domains' / 'toy' / 'frontier.md').write_text('listed\n')

        def level(root, unit):
            del root  # Unused.
            return seal.AGENT if unit == 'toy' else seal.DRAFT

        with mock.patch.object(paper_record,
                               'open_questions',
                               return_value=['a', 'b', 'c']), \
                mock.patch.object(paper_record, 'unstated_questions',
                                  return_value=frozenset({'b'})), \
                mock.patch.object(seal, 'level', side_effect=level), \
                mock.patch.object(estimate.domains, 'list_names',
                                  return_value=['toy']):
            rows = estimate.plan(self.root, 'toy',
                                 paper.PaperOptions(until=paper.CHALLENGES))
        self.assertEqual((rows[-1].kind, rows[-1].count), ('challenge', 2))
        self.assertIn('2 open questions without', rows[-1].note)


class AutoSolveEstimateTest(fake_repo.TestCase):
    """What ``auto-solve --estimate`` prints for the toy challenge, a bound
    with two sides."""

    _QUESTION = 'worst_ratio'

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)
        folder = self.root / 'domains' / 'toy' / 'paper_runs'
        folder.mkdir(parents=True)
        (folder / 'toy-1201-0000.json').write_text(
            json.dumps(
                _record('2026-12-01T00:00:00+00:00', [
                    _run('solve toy@worst_ratio', 600, 6, role='solver'),
                    _run('solve toy@worst_ratio', 600, 6, role='solver'),
                ])))
        fake_repo.init_git(self.root)

    def _estimate(self,
                  solvers,
                  rounds,
                  question=_QUESTION,
                  planning=False,
                  advisor=False) -> str:
        return estimate.of_auto_solve(self.root,
                                      question,
                                      solvers,
                                      rounds,
                                      git_runner=fake_repo.git_runner,
                                      planning=planning,
                                      advisor=advisor)

    def test_the_rounds_times_the_solvers_of_a_round(self):
        text = self._estimate(3, 2)
        self.assertIn(f'the Solvers on toy@{self._QUESTION}', text)
        self.assertIn(
            '| solve | 6 | 4k | 12 min | 2 round(s) of 3 Solver(s), 3 at '
            'once, on lower, upper |', text)
        self.assertIn(
            'took 600 tokens, weighted, and 6 min on average over '
            'the 2', text)
        # One Solver at once still starts one for each direction.
        self.assertIn('| solve | 2 | 1k | 12 min | 1 round(s) of 2 Solver(s)',
                      self._estimate(1, 1))

    def test_the_rounds_that_start_with_a_planner_are_named(self):
        self.assertNotIn('With planning', self._estimate(3, 2))
        # Three Solvers on two directions: every round is worth a plan.
        self.assertIn('With planning, 2 of the round(s) start with one more',
                      self._estimate(3, 2, planning=True))
        # One Solver for each direction: every round but the first.
        self.assertIn('With planning, 2 of the round(s) start with one more',
                      self._estimate(2, 3, planning=True))
        self.assertNotIn('With planning', self._estimate(2, 1, planning=True))
        # With attempts on record, the first round too.
        unit = f'toy@{self._QUESTION}'
        path = solve.state_path(self.root, unit)
        path.parent.mkdir(parents=True)
        path.write_text(
            json.dumps({
                'challenge': unit,
                'attempts': [{
                    'side': 'lower'
                }],
                'base': 'another commit',
                'rounds': 4
            }))
        self.assertIn('With planning, 1 of the round(s) start with one more',
                      self._estimate(2, 1, planning=True))

    def test_the_rounds_that_may_start_with_an_advisor_are_named(self):
        self.assertNotIn('With the Advisor', self._estimate(2, 3))
        # Every round but the first, at most.
        self.assertIn(
            'With the Advisor, at most 2 of the round(s) start with one more',
            self._estimate(2, 3, advisor=True))
        self.assertNotIn('With the Advisor', self._estimate(2, 1, advisor=True))
        unit = f'toy@{self._QUESTION}'
        path = solve.state_path(self.root, unit)
        path.parent.mkdir(parents=True)
        state = {
            'challenge': unit,
            'attempts': [{
                'side': 'lower',
                'outcome': 'verified',
                'run_id': 'r1'
            }, {
                'side': 'upper',
                'outcome': 'not verified',
                'run_id': 'r2'
            }],
            'base': fake_repo.git(self.root, 'rev-parse', 'HEAD'),
            'rounds': 1
        }
        # With an attempt that ran and did not hold, and that no Advisor
        # has read, the next round too: both of the two that are left.
        path.write_text(json.dumps(state))
        self.assertIn('With the Advisor, at most 2 of the round(s)',
                      self._estimate(2, 3, advisor=True))
        # Once an Advisor has read it, or if every attempt held, not the
        # next round.
        path.write_text(json.dumps({**state, 'advised': 2}))
        self.assertIn('With the Advisor, at most 1 of the round(s)',
                      self._estimate(2, 3, advisor=True))
        path.write_text(json.dumps({
            **state, 'attempts': state['attempts'][:1]
        }))
        self.assertIn('With the Advisor, at most 1 of the round(s)',
                      self._estimate(2, 3, advisor=True))

    def test_the_rounds_run_from_this_commit_are_not_counted(self):
        unit = f'toy@{self._QUESTION}'
        path = solve.state_path(self.root, unit)
        path.parent.mkdir(parents=True)
        path.write_text(
            json.dumps({
                'challenge': unit,
                'attempts': [],
                'base': fake_repo.git(self.root, 'rev-parse', 'HEAD'),
                'rounds': 1
            }))
        text = self._estimate(2, 3)
        self.assertIn('| solve | 4 |', text)
        self.assertIn('; 1 round(s) ran before |', text)

    def test_a_question_that_no_register_has(self):
        with self.assertRaisesRegex(pipeline.PipelineError, 'no register'):
            self._estimate(2, 2, question='unknown')


if __name__ == '__main__':
    unittest.main()
