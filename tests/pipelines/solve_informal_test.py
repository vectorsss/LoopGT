"""Tests for the informal proof in a Solver's brief and in the planner's
task (``loopgt.pipelines.solve_briefs``).

As in ``solve_test``, the Solvers and the planner are scripted and Lean is a
stand-in; git, the work trees and the runs are real.
"""

import types
import unittest

from loopgt.pipelines import solve
from loopgt.pipelines import solve_briefs
from tests import fake_repo
from tests.pipelines import solve_test
from tests.records import informal_test

QUESTION = informal_test.QUESTION
route = solve_test.route
_UPPER = 'worst_ratio_upper_3_over_2_informal'
_LOWER = 'worst_ratio_lower_5_over_4_informal'
_LINE = ('*   An informal proof of `upper` 3/2 exists: '
         f'`results/{_UPPER}/proof.md`. Agents checked it and Lean did not, '
         'so one of its lemmas may be wrong. A solution at that value, or at '
         'a better one, proves it in Lean: follow its lemmas, and where one '
         'does not hold, say which in your closing lines.')


class LinesTest(unittest.TestCase):
    """What a brief says of an informal proof."""

    def test_a_brief_names_the_proof_of_its_direction(self):
        challenge = types.SimpleNamespace(unit='toy@worst_ratio')
        proofs = {
            'upper': {
                'result': _UPPER,
                'value': '3/2'
            },
            'lower': {
                'result': _LOWER,
                'value': '5/4'
            }
        }
        text = solve_briefs.brief(challenge, 'upper', {}, [], proofs=proofs)
        self.assertIn(
            '*   No solution of `upper` exists yet: beat the baseline of the '
            f'challenge.\n{_LINE}\n', text)
        self.assertNotIn(_LOWER, text)
        self.assertNotIn('An informal proof',
                         solve_briefs.brief(challenge, 'upper', {}, []))
        # A planner reads every direction, and a conjecture has no value.
        self.assertEqual([
            line.split(':')[0] for line in solve_briefs.informal_lines(proofs)
        ], [
            '*   An informal proof of `lower` 5/4 exists',
            '*   An informal proof of `upper` 3/2 exists'
        ])
        self.assertIn(
            '*   An informal proof of `proof` exists: `results/x/proof.md`.',
            solve_briefs.informal_lines(
                {'proof': {
                    'result': 'x',
                    'value': None
                }})[0])


class SchedulerTest(informal_test.InformalTestCase):
    """The scheduler names the informal proof that stands to the Solvers of
    its direction and to the planner."""

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        self.write_informal('upper', '3/2', **informal_test.APPROVED)
        fake_repo.init_git(self.root)
        self.lean = solve_test.ProvedTheorems()

    def test_the_solvers_of_its_direction_and_the_planner_read_it(self):
        self.assertEqual(
            solve_briefs.informal_proofs(
                self.root, types.SimpleNamespace(domain='toy',
                                                 question=QUESTION)),
            {'upper': {
                'result': _UPPER,
                'value': '3/2'
            }})
        solver = solve_test.ScriptedSolver(
            self.lean, {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '7/5'
                }],
                'upper': [{
                    'value': '3/2'
                }]
            })
        planner = solve_test.ScriptedPlanner([{
            'routes': [
                route('lower', 'Cycles'),
                route('upper', 'Formalise the informal proof'),
                route('lower', 'Search')
            ]
        }])
        outcome = solve.solve(self.root,
                              'toy',
                              QUESTION,
                              solve.SolveOptions(solvers=3,
                                                 rounds=1,
                                                 planning=True),
                              environ=fake_repo.ENVIRON,
                              executor=fake_repo.reporting(
                                  solve_test.agents(solver, planner)),
                              runner_factory=lambda env: self.lean,
                              git_runner=fake_repo.git_runner,
                              log=lambda line: None)
        (upper,) = solver.tasks['upper']
        self.assertIn(_LINE, upper)
        self.assertEqual(len(solver.tasks['lower']), 2)
        for task in solver.tasks['lower']:
            self.assertNotIn('An informal proof', task)
        self.assertEqual(len(planner.tasks), 1)
        self.assertIn(_LINE, planner.tasks[0])
        # The Solver that followed it proved its value in Lean.
        self.assertEqual([(entry['outcome'], entry['value'])
                          for entry in outcome.attempts
                          if entry['side'] == 'upper'], [('verified', '3/2')])


if __name__ == '__main__':
    unittest.main()
