"""Tests for loopgt.pipelines.solve_planning, and for the rounds of the
scheduler that have a plan.

As in ``solve_test``, the Solvers and the planner are scripted and Lean is a
stand-in; git, the work trees and the runs are real.
"""

import json
import pathlib
import types
import unittest

from loopgt.launcher import run_record
from loopgt.pipelines import solve
from loopgt.pipelines import solve_planning
from tests import fake_repo
from tests.pipelines import solve_test

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
QUESTION = solve_test.QUESTION
SIDES = ('lower', 'upper')
route = solve_test.route


class WantedTest(unittest.TestCase):
    """Which rounds are worth a plan."""

    def test_a_first_round_of_one_solver_each_is_not(self):
        self.assertFalse(solve_planning.wanted(['lower', 'upper'], []))

    def test_two_solvers_in_a_direction_or_attempts_on_record_are(self):
        self.assertTrue(solve_planning.wanted(['lower', 'upper', 'lower'], []))
        self.assertTrue(solve_planning.wanted(['lower', 'upper'], [{}]))


class ParseTest(unittest.TestCase):
    """The form of a plan."""

    def _problems(self, routes, count=None) -> list[str]:
        found, problems = solve_planning.parse(
            {'routes': routes}, SIDES,
            len(routes) if count is None else count)
        # With a violation the routes do not count.
        self.assertEqual(found, [] if problems else found)
        return problems

    def test_a_plan_with_its_form(self):
        plan = {
            'routes': [
                route('lower', ' LP duality ', avoid=None),
                route('upper', 'Induction', avoid='Run x: the base case.'),
                route('upper', 'Search', avoid='')
            ],
            'literature': None
        }
        found, problems = solve_planning.parse(plan, SIDES, 3)
        self.assertEqual(problems, [])
        self.assertEqual(
            found[0],
            solve_planning.Route('lower', 'LP duality', 'Start with it.'))
        self.assertEqual([entry.side for entry in found],
                         ['lower', 'upper', 'upper'])
        self.assertEqual(found[1].avoid, 'Run x: the base case.')

    def test_what_is_no_plan(self):
        for plan in (None, [], {}, {'routes': 'none'}, 'text'):
            with self.subTest(plan=plan):
                self.assertEqual(
                    solve_planning.parse(plan, SIDES, 2),
                    ([], ['the plan is not an object with a list '
                          '"routes"']))

    def test_one_route_for_each_solver(self):
        self.assertIn(
            'the plan has 2 route(s) for 3 Solver(s)',
            self._problems(
                [route('lower', 'A'), route('upper', 'B')], 3))

    def test_each_direction_keeps_a_route(self):
        self.assertEqual(
            self._problems([route('lower', 'A'),
                            route('lower', 'B')]),
            ['the direction "upper" has no route'])

    def test_a_route_names_a_direction_a_family_and_a_route(self):
        cases = (
            (route('proof', 'A'), 'names no direction'),
            ('no object', 'names no direction'),
            (route('upper', ''), 'lacks a "family"'),
            (route('upper', 'F' * 81), 'lacks a "family"'),
            (route('upper', 'A', text='  '), 'lacks a "family"'),
            (route('upper', 'A', avoid=3), 'has an "avoid"'),
        )
        for entry, expected in cases:
            with self.subTest(entry=entry):
                found = self._problems([route('lower', 'A'), entry])
                self.assertTrue(any(expected in problem for problem in found),
                                found)

    def test_two_routes_of_a_direction_differ_in_their_family(self):
        self.assertEqual(
            self._problems([
                route('lower', 'LP duality'),
                route('lower', 'lp  Duality'),
                route('upper', 'LP duality')
            ]), ['two routes of "lower" have the same family'])


class TaskTest(unittest.TestCase):
    """What the planner is asked."""

    def test_the_task(self):
        challenge = types.SimpleNamespace(unit='toy@worst_ratio')
        text = solve_planning.task(challenge, ['lower', 'upper', 'lower'],
                                   ['*   The best `lower` so far: 3/2.'],
                                   ['*   `lower`, run `r1`: verified, 3/2.'])
        self.assertIn('the challenge `toy@worst_ratio`', text)
        self.assertIn(
            f'follow `{solve_planning.PROMPT}`, not '
            '`agents/prompts/research_loop.md`', text)
        self.assertIn(
            'The round has 3 Solver(s). The scheduler would put 2 '
            'on `lower`, 1 on `upper`', text)
        self.assertIn('*   The best `lower` so far: 3/2.', text)
        self.assertIn('Earlier attempts:\n\n*   `lower`, run `r1`', text)
        self.assertIn(f'{solve_planning.NAME} in your run directory', text)
        first = solve_planning.task(challenge, ['lower', 'upper'], [], [])
        self.assertIn('No solution of the challenge exists yet.', first)
        self.assertIn('No attempt has been made yet.', first)

    def test_the_prompt_shows_the_form_that_is_checked(self):
        prompt = (_REPO_ROOT / solve_planning.PROMPT).read_text('utf-8')
        self.assertIn(f'`{solve_planning.NAME}`', prompt)
        example = json.loads(prompt.split('```json\n')[1].split('```')[0])
        example['routes'][0]['direction'] = 'lower'
        example['routes'].append(route('upper', 'Another'))
        self.assertEqual(solve_planning.parse(example, SIDES, 2)[1], [])


class PlannedRoundTest(fake_repo.TestCase):
    """The scheduler with a planner, on the toy challenge, a bound with two
    sides."""

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        fake_repo.write_solvable(self.root)
        fake_repo.init_git(self.root)
        self.lean = solve_test.ProvedTheorems()
        self.solver = None
        self.planner = None
        self.lines = []

    def solve(self, plans, routes, **options) -> solve.SolveOutcome:
        """Runs the scheduler with a scripted Solver and a scripted planner
        that writes ``routes``, one plan a run."""
        self.solver = solve_test.ScriptedSolver(self.lean, plans)
        # A callable in the place of the plans plays the planner itself.
        self.planner = (routes if callable(routes) else
                        solve_test.ScriptedPlanner(routes))
        options.setdefault('rounds', 1)
        options.setdefault('planning', True)
        return solve.solve(self.root,
                           'toy',
                           QUESTION,
                           solve.SolveOptions(**options),
                           environ=fake_repo.ENVIRON,
                           executor=fake_repo.reporting(
                               solve_test.agents(self.solver, self.planner)),
                           runner_factory=lambda env: self.lean,
                           git_runner=fake_repo.git_runner,
                           log=self.lines.append)

    def test_a_first_round_of_one_solver_each_has_no_planner(self):
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }],
                'upper': [{
                    'value': '2'
                }]
            }, [])
        self.assertEqual(self.planner.tasks, [])
        self.assertEqual(outcome.plans, ())
        self.assertNotIn('Route for this run', self.solver.tasks['lower'][0])
        self.assertEqual([entry['family'] for entry in outcome.attempts],
                         ['', ''])

    def test_two_solvers_in_a_direction_get_routes_that_differ(self):
        plan = {
            'routes': [
                route('lower', 'Cycles', 'Try a cycle of three players.'),
                route('upper', 'LP duality', avoid='Run r0: the dual is weak.'),
                route('lower', 'Search')
            ]
        }
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '2'
                }]
            }, [plan],
            solvers=3)
        self.assertEqual(len(self.planner.tasks), 1)
        task = self.planner.tasks[0]
        self.assertIn('The scheduler would put 2 on `lower`, 1 on `upper`',
                      task)
        lower = '\n'.join(self.solver.tasks['lower'])
        self.assertIn('*   Family: Cycles.\n*   Route: Try a cycle of three',
                      lower)
        self.assertIn('*   Family: Search.', lower)
        self.assertIn(
            'The other Solvers of this round take: `upper`, LP duality; '
            '`lower`, Search. Do not repeat their routes.', lower)
        (upper,) = self.solver.tasks['upper']
        self.assertIn('*   Avoid: Run r0: the dual is weak.', upper)
        self.assertIn(
            "The route is another agent's advice, which nobody checked, not "
            'an order.', upper)
        # The plan is kept with its round, and its run is one of the
        # invocation's.
        self.assertEqual(len(outcome.plans), 1)
        kept = outcome.plans[0]
        self.assertEqual(kept['round'], 1)
        self.assertEqual(kept['base'],
                         fake_repo.git(self.root, 'rev-parse', 'HEAD'))
        self.assertIn(kept['run_id'], outcome.run_ids)
        self.assertEqual([entry['family'] for entry in kept['routes']],
                         ['Cycles', 'LP duality', 'Search'])
        self.assertEqual(
            sorted((entry['side'], entry['family'], entry['round'])
                   for entry in outcome.attempts), [('lower', 'Cycles', 1),
                                                    ('lower', 'Search', 1),
                                                    ('upper', 'LP duality', 1)])
        self.assertTrue((self.root / 'runs' / kept['run_id'] /
                         solve_planning.NAME).is_file())
        # The planner's tree is gone, and it left the work tree as it was.
        self.assertEqual(
            fake_repo.git(self.root, 'worktree', 'list').count('\n'), 0)
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')

    def test_the_planner_may_split_the_solvers_otherwise(self):
        plan = {
            'routes': [
                route('lower', 'Cycles'),
                route('upper', 'LP duality'),
                route('upper', 'Potential')
            ]
        }
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }],
                'upper': [{
                    'value': '2'
                }, {
                    'value': '9/5'
                }]
            }, [plan],
            solvers=3)
        self.assertEqual(sorted(entry['side'] for entry in outcome.attempts),
                         ['lower', 'upper', 'upper'])
        self.assertTrue(
            any('lower (Cycles), upper (LP duality), upper (Potential)' in line
                for line in self.lines), self.lines)

    def test_a_later_round_is_planned_and_told_of_the_attempts(self):
        plan = {
            'routes': [route('lower', 'Cycles'),
                       route('upper', 'LP duality')]
        }
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12',
                    'method': 'a cycle of three players'
                }, {
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '2'
                }, {
                    'value': '9/5'
                }]
            }, [plan],
            rounds=2)
        # The first round has nothing to plan from; the second has.
        self.assertEqual(len(self.planner.tasks), 1)
        task = self.planner.tasks[0]
        self.assertIn('Earlier attempts:', task)
        self.assertRegex(
            task, r'\*   `lower`, run `[^`]+`: verified, 17/12\. Method: a '
            'cycle of three players')
        self.assertIn('*   The best `upper` so far: 2, by', task)
        self.assertEqual([plan['round'] for plan in outcome.plans], [2])
        self.assertEqual([entry['family'] for entry in outcome.attempts],
                         ['', '', 'Cycles', 'LP duality'])
        self.assertEqual(outcome.best['lower']['value'], '3/2')

    def test_a_plan_that_fails_its_check_is_not_used(self):
        plan = {
            'routes': [
                route('lower', 'Cycles'),
                route('upper', 'LP duality'),
                route('lower', 'cycles')
            ]
        }
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '2'
                }]
            }, [plan],
            solvers=3)
        self.assertTrue(
            any('is not used: two routes of "lower" have the same family' in
                line for line in self.lines), self.lines)
        self.assertNotIn('Route for this run',
                         '\n'.join(self.solver.tasks['lower']))
        # The round ran as the scheduler deals it, and the run is recorded.
        self.assertEqual(len(outcome.attempts), 3)
        self.assertEqual(len(outcome.plans), 1)
        kept = outcome.plans[0]
        self.assertEqual(kept['routes'], [])
        self.assertIn(kept['run_id'], outcome.run_ids)

    def test_a_planner_that_cannot_start_leaves_plain_briefs(self):

        def not_installed(argv, cwd, env, stdin):
            raise run_record.AgentNotFoundError('no agent on PATH')

        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '2'
                }]
            },
            not_installed,
            solvers=3)
        self.assertTrue(
            any('no plan for this round, since the planner did not run: no '
                'agent on PATH' in line for line in self.lines), self.lines)
        # The round runs, with plain briefs and no planner's run.
        self.assertEqual(len(outcome.attempts), 3)
        self.assertEqual(outcome.plans, ())
        self.assertNotIn('Route for this run',
                         '\n'.join(self.solver.tasks['lower']))

    def test_a_planner_that_fails_or_writes_no_plan_leaves_plain_briefs(self):
        plans = {
            'lower': [{
                'value': '17/12'
            }, {
                'value': '3/2'
            }, {
                'value': '8/5'
            }, {
                'value': '5/3'
            }],
            'upper': [{
                'value': '2'
            }, {
                'value': '9/5'
            }]
        }
        outcome = self.solve(plans, [None, 'no JSON'], solvers=3, rounds=2)
        self.assertEqual(len(self.planner.tasks), 2)
        self.assertTrue(
            any('ended with status "failed"' in line for line in self.lines),
            self.lines)
        self.assertTrue(
            any('the plan is not an object' in line for line in self.lines),
            self.lines)
        self.assertEqual(len(outcome.attempts), 6)
        self.assertNotIn('Route for this run',
                         '\n'.join(self.solver.tasks['lower']))

    def test_without_planning_no_planner_runs(self):
        self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '2'
                }]
            }, [],
            solvers=3,
            planning=False)
        self.assertEqual(self.planner.tasks, [])


if __name__ == '__main__':
    unittest.main()
