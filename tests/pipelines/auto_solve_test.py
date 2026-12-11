"""Tests for loopgt.pipelines.auto_solve: Solvers on one challenge, delivered
as solutions.

The Solvers are scripted and Lean is a stand-in, as in ``solve_test``; git,
the work trees, the runs, the records and the gate are real.
"""

import shutil
import unittest

from loopgt.launcher import run_record
from loopgt.pipelines import auto_solve
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import solve
from loopgt.records import searched
from loopgt.records import unit_runs
from ci.gate import commit_messages
from ci.gate import review_gate
from ci.gate import run_records
from tests import fake_repo
from tests.ci import lock_fixture
from tests.pipelines import solve_test

QUESTION = solve_test.QUESTION
UNIT = f'toy@{QUESTION}'
LOWER = 'worst_ratio_lower_17_over_12'
UPPER = 'worst_ratio_upper_2'


def _quiet(_):
    pass


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class AutoSolveTest(fake_repo.TestCase):
    """auto-solve on the toy challenge, a bound with two sides."""

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        fake_repo.write_solvable(self.root)
        lock_fixture.publish_runs(self.root)
        fake_repo.init_git(self.root)
        self.base = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        self.lean = solve_test.ProvedTheorems()
        self.git_runner = fake_repo.RecordingRunner()

    def solve(self,
              plans,
              deliver=delivery.COMMIT,
              environ=None,
              planner=None,
              advisor=None,
              merge=delivery.MERGE_AUTO,
              **options) -> auto_solve.AutoSolveOutcome:
        """Runs auto-solve with a scripted Solver that follows plans, and
        a scripted planner and a scripted Advisor if they are given."""
        options.setdefault('rounds', 1)
        options.setdefault('planning', planner is not None)
        options.setdefault('advisor', advisor is not None)
        return auto_solve.auto_solve(
            self.root,
            QUESTION,
            auto_solve.AutoSolveOptions(scheduler=solve.SolveOptions(**options),
                                        deliver=deliver,
                                        merge=merge),
            environ=fake_repo.ENVIRON if environ is None else environ,
            executor=fake_repo.reporting(
                solve_test.agents(solve_test.ScriptedSolver(self.lean, plans),
                                  planner, advisor)),
            runner_factory=lambda env: self.lean,
            git_runner=self.git_runner,
            log=_quiet)

    def git(self, *args: str) -> str:
        """Runs git in the repository."""
        return fake_repo.git(self.root, *args)

    def files(self, branch: str) -> list[str]:
        """What a branch changes from the base."""
        return self.git('diff', '--name-only', self.base, branch).split()

    def entries(self, branch: str, claim: str) -> list[dict]:
        """The record of runs of a result on a branch."""
        return unit_runs.parse(
            self.git('show', f'{branch}:results/{claim}/runs.json'))

    def assert_gate_passes(self, branch: str) -> None:
        """The gate takes the branch as a pull request under the strict
        rules, in a work tree of its head."""
        head = self.git('rev-parse', branch)
        self.git('switch', '-q', branch)
        try:
            self.assertEqual(
                review_gate.check(self.root, self.base, head, True).problems,
                [])
            self.assertEqual(
                run_records.check(self.root, self.base, head, True).problems,
                [])
            messages = commit_messages.check(self.root, self.base, head)
            self.assertEqual([
                found.failures for found in messages.values() if found.failures
            ], [])
        finally:
            self.git('switch', '-q', 'main')

    def test_each_verified_direction_is_a_solution_branch(self):
        outcome = self.solve({
            'lower': [{
                'value': '17/12',
                'searched': 'n <= 6; exhaustive; nothing above 17/12',
                'helper': True
            }],
            'upper': [{
                'value': '2'
            }]
        })
        self.assertEqual([found.claim for found in outcome.solutions],
                         [LOWER, UPPER])
        lower, upper = outcome.solutions[0], outcome.solutions[1]
        self.assertEqual(lower.branch,
                         'agent/solve-worst-ratio-lower-17-over-12')
        for found in outcome.solutions:
            # One commit from the base; HEAD back on main, the tree clean.
            self.assertEqual(
                self.git('rev-list', '--count', f'{self.base}..{found.branch}'),
                '1')
            self.assert_gate_passes(found.branch)
        self.assertEqual(self.git('branch', '--show-current'), 'main')
        self.assertEqual(self.git('status', '--porcelain'), '')
        # The scheduler's branches are gone: each solution has its own.
        self.assertEqual(
            sorted(
                self.git('branch', '--format=%(refname:short)', '--list',
                         'agent/*').split()),
            sorted(found.branch for found in outcome.solutions))
        # Each run goes with its direction, with the runs it started.
        runs = [entry['run_id'] for entry in self.entries(lower.branch, LOWER)]
        self.assertEqual(runs, [*lower.runs])
        self.assertEqual(runs[1:], [solve_test.HELPER])
        self.assertEqual(len(self.entries(upper.branch, UPPER)), 1)
        self.assertIn(f'results/{LOWER}/runs/{runs[0]}/prompt.md',
                      self.files(lower.branch))
        self.assertEqual(
            searched.parse(
                self.git('show', f'{lower.branch}:{searched.path(LOWER)}')), [
                    searched.entry(UNIT, 'lower', runs[0],
                                   'n <= 6; exhaustive; nothing above 17/12')
                ])
        self.assertNotIn(searched.path(UPPER), self.files(upper.branch))
        self.assertEqual(outcome.not_delivered, ())

    def test_runs_without_a_solution_go_with_the_first_one(self):
        outcome = self.solve({
            'lower': [{
                'value': '17/12',
                'proves': False,
                'searched': 'cycles of three players; by hand; none above 1'
            }],
            'upper': [{
                'value': '2'
            }]
        })
        self.assertEqual(len(outcome.solutions), 1)
        found = outcome.solutions[0]
        self.assertEqual(found.claim, UPPER)
        self.assertEqual(len(found.runs), 2)
        self.assertEqual(found.searched, 1)
        self.assertEqual(
            searched.parse(
                self.git('show',
                         f'{found.branch}:{searched.path(UPPER)}'))[0]['side'],
            'lower')
        self.assert_gate_passes(found.branch)

    def test_failed_attempts_alone_are_not_delivered(self):
        outcome = self.solve({
            'lower': [{
                'value': '17/12',
                'proves': False,
                'searched': 'n <= 5; exhaustive; none'
            }],
            'upper': [{
                'value': '2',
                'proves': False
            }]
        })
        self.assertEqual(outcome.solutions, ())
        self.assertEqual([entry['text'] for entry in outcome.not_delivered],
                         ['n <= 5; exhaustive; none'])
        self.assertEqual(
            self.git('branch', '--format=%(refname:short)', '--list',
                     'agent/*'), '')
        self.assertEqual(self.git('rev-parse', 'HEAD'), self.base)

    def test_crossing_sides_deliver_nothing(self):
        outcome = self.solve({
            'lower': [{
                'value': '3'
            }],
            'upper': [{
                'value': '2'
            }]
        })
        self.assertIn('cannot both hold', outcome.crossing)
        self.assertEqual(outcome.solutions, ())

    def test_none_leaves_the_verified_attempts_on_their_branches(self):
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }],
                'upper': [{
                    'value': '2'
                }]
            },
            deliver=delivery.NONE)
        self.assertEqual(outcome.solutions, ())
        self.assertEqual(
            sorted(
                self.git('branch', '--format=%(refname:short)', '--list',
                         'agent/*').split()),
            sorted(entry['branch'] for entry in outcome.best.values()))
        self.assertEqual(len(outcome.not_delivered), 0)

    def test_pr_pushes_and_opens_a_pull_request_of_each(self):
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }],
                'upper': [{
                    'value': '2'
                }]
            },
            deliver=delivery.PR)
        remote = [argv for argv, _ in self.git_runner.remote_calls()]
        for found in outcome.solutions:
            self.assertIn(['git', 'push', '-u', 'origin', found.branch], remote)
            self.assertTrue(found.delivered.pushed)
            self.assertEqual(found.delivered.pull_request,
                             'https://github.com/o/r/pull/9')
        created = [argv for argv in remote if argv[1:3] == ['pr', 'create']]
        self.assertEqual(len(created), 2)
        body = created[0][created[0].index('--body') + 1]
        self.assertIn(
            'Question: Q1\nAgent: scripted 1.0\nModel: '
            'scripted-model\n', body)
        # The runs of the invocation, for whoever counts tokens above it.
        self.assertEqual(len(outcome.run_ids), 2)
        self.assertIn('round', outcome.ended)

    def _created(self, merge: str) -> list[str]:
        """The command that opened the pull request of one solution."""
        self.solve({'upper': [{
            'value': '2'
        }]},
                   deliver=delivery.PR,
                   merge=merge)
        created = [
            argv for argv, _ in self.git_runner.remote_calls()
            if argv[1:3] == ['pr', 'create']
        ]
        self.assertEqual(len(created), 1)
        return created[0]

    def test_a_pull_request_carries_no_label_by_default(self):
        self.assertNotIn('--label', self._created(delivery.MERGE_AUTO))

    def test_a_pull_request_that_waits_carries_the_label(self):
        self.assertEqual(
            self._created(delivery.MERGE_WAIT)[-2:], ['--label', 'hold'])

    def test_an_unknown_merge_mode_is_refused(self):
        with self.assertRaisesRegex(pipeline.PipelineError, 'merge mode'):
            self.solve({}, merge='now')

    def test_a_run_is_delivered_once(self):
        first = self.solve({
            'lower': [{
                'value': '17/12'
            }],
            'upper': [{
                'value': '2',
                'proves': False
            }]
        })
        second = self.solve(
            {
                'lower': [{
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '9/5'
                }]
            },
            rounds=2)
        delivered = [run for found in first.solutions for run in found.runs]
        self.assertEqual(len(delivered), 2)
        later = [run for found in second.solutions for run in found.runs]
        self.assertEqual(len(later), 2)
        self.assertFalse(set(delivered) & set(later))

    def test_an_advisor_goes_with_the_first_solution_of_its_round(self):
        advisor = solve_test.ScriptedAdvisor([{
            'notes': ['Import only what the proof uses.']
        }])
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '9/5',
                    'proves': False
                }, {
                    'value': '2'
                }]
            },
            advisor=advisor,
            rounds=2)
        self.assertEqual(len(advisor.tasks), 1)
        self.assertEqual([found.claim for found in outcome.solutions],
                         ['worst_ratio_lower_3_over_2', UPPER])
        lower, upper = outcome.solutions[0], outcome.solutions[1]
        # The Advisor read the first round and started the second, whose
        # attempts both solutions have: it goes with the first of them, with
        # its prompt, and the failed attempt with the solution of its side.
        self.assertEqual(
            sorted(entry['role']
                   for entry in self.entries(lower.branch, lower.claim)),
            ['researcher', 'solver', 'solver'])
        self.assertEqual(
            [entry['role'] for entry in self.entries(upper.branch, UPPER)],
            ['solver', 'solver'])
        advised = [
            entry['run_id']
            for entry in self.entries(lower.branch, lower.claim)
            if entry['role'] == 'researcher'
        ]
        self.assertIn(f'results/{lower.claim}/runs/{advised[0]}/prompt.md',
                      self.files(lower.branch))
        # The notes themselves are not committed: they are in runs/.
        self.assertFalse(
            [path for path in self.files(lower.branch) if 'advice' in path])
        self.assert_gate_passes(lower.branch)
        self.assert_gate_passes(upper.branch)

    def test_a_planner_goes_with_the_first_solution_of_its_round(self):
        planner = solve_test.ScriptedPlanner([{
            'routes': [
                solve_test.route('lower', 'Cycles'),
                solve_test.route('upper', 'LP duality'),
                solve_test.route('lower', 'Search')
            ]
        }])
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '4/3'
                }],
                'upper': [{
                    'value': '2'
                }]
            },
            planner=planner,
            solvers=3)
        self.assertEqual([found.claim for found in outcome.solutions],
                         [LOWER, UPPER])
        lower, upper = outcome.solutions[0], outcome.solutions[1]
        roles = [entry['role'] for entry in self.entries(lower.branch, LOWER)]
        self.assertEqual(sorted(roles), ['researcher', 'solver', 'solver'])
        self.assertEqual(
            [entry['role'] for entry in self.entries(upper.branch, UPPER)],
            ['solver'])
        planned = [
            entry['run_id']
            for entry in self.entries(lower.branch, LOWER)
            if entry['role'] == 'researcher'
        ]
        self.assertIn(f'results/{LOWER}/runs/{planned[0]}/prompt.md',
                      self.files(lower.branch))
        # The gate reads both as solutions' pull requests.
        self.assert_gate_passes(lower.branch)
        self.assert_gate_passes(upper.branch)
        # It is delivered once: a later round's solution has its own.
        later_planner = solve_test.ScriptedPlanner([{
            'routes': [
                solve_test.route('lower', 'Cycles'),
                solve_test.route('upper', 'Potential')
            ]
        }])
        later = self.solve(
            {
                'lower': [{
                    'value': '4/3'
                }],
                'upper': [{
                    'value': '9/5'
                }]
            },
            planner=later_planner,
            rounds=2)
        runs = [
            entry for found in later.solutions
            for entry in self.entries(found.branch, found.claim)
        ]
        self.assertEqual(sorted(entry['role'] for entry in runs),
                         ['researcher', 'solver', 'solver'])
        self.assertNotIn(planned[0], [entry['run_id'] for entry in runs])
        # It went with the first of the two, as a run without a solution.
        first = later.solutions[0]
        self.assertIn('researcher', [
            entry['role'] for entry in self.entries(first.branch, first.claim)
        ])

    def test_the_planner_of_a_round_without_a_solution_is_not_delivered(self):
        planner = solve_test.ScriptedPlanner([{
            'routes': [
                solve_test.route('lower', 'Cycles'),
                solve_test.route('upper', 'LP duality'),
                solve_test.route('lower', 'Search')
            ]
        }])
        outcome = self.solve(
            {
                'lower': [{
                    'value': '17/12',
                    'proves': False
                }, {
                    'value': '4/3',
                    'proves': False
                }],
                'upper': [{
                    'value': '2',
                    'proves': False
                }]
            },
            planner=planner,
            solvers=3)
        self.assertEqual(len(planner.tasks), 1)
        self.assertEqual(outcome.solutions, ())
        self.assertEqual(self.git('branch', '--list', 'agent/solve-*'), '')

    def test_it_refuses_an_agent_run_and_another_branch(self):
        with self.assertRaisesRegex(pipeline.PipelineError, 'agent\'s run'):
            self.solve({},
                       environ={
                           **fake_repo.ENVIRON, run_record.RUN_DIR_ENV: 'runs/x'
                       })
        self.git('switch', '-q', '-c', 'elsewhere')
        with self.assertRaisesRegex(pipeline.PipelineError, 'on main'):
            self.solve({})
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'no register has the question'):
            auto_solve.auto_solve(self.root, 'no_such_question')


if __name__ == '__main__':
    unittest.main()
