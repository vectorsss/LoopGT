"""Tests for the steps of loopgt.pipelines.solve: the scheduler as a task of
the executor, with the default policy and with an Orchestrator.

The agents are scripted and Lean is a stand-in; git, the work trees, the
runs and the checks are real.
"""

import json

from loopgt.launcher import run_record
from loopgt.pipelines import auto_solve
from loopgt.pipelines import executor
from loopgt.pipelines import inbox
from loopgt.pipelines import orchestrator
from loopgt.pipelines import pipeline
from loopgt.pipelines import solve
from loopgt.pipelines import solve_delivery
from loopgt.pipelines import solve_literature
from loopgt.pipelines import solve_planning
from loopgt.records import scaffold
from tests import fake_repo
from tests.pipelines import solve_test

QUESTION = solve_test.QUESTION
UNIT = f'toy@{QUESTION}'
BOTH = {'lower': [{'value': '17/12'}], 'upper': [{'value': '2'}]}
# An attempt that Lean does not prove, in either direction.
FAILED = {
    'value': '3/2',
    'proves': False,
    'obstacle': 'the potential does not telescope'
}


class ScriptedOrchestrator(solve_test.ScriptedPlanner):
    """Plays the Orchestrator: it writes the next of its decisions to its
    run directory."""
    name = orchestrator.NAME


class ScriptedSearch(solve_test.ScriptedPlanner):
    """Plays the Reviewer that searches the literature."""
    name = solve_literature.NAME


def decision(action: str,
             why: str = 'It is worth its cost.',
             **arguments) -> dict:
    """Returns a decision, as ``decision.json`` holds it."""
    return {'action': action, 'arguments': arguments, 'why': why}


def menu_of(task: str) -> str:
    """The menu in the task of a decision."""
    return task.split('## The menu')[1]


def finding(**fields) -> dict:
    """Returns a finding of a search, with a source record of a model."""
    source = fake_repo.source()
    del source['uses']
    return {
        'source': source,
        'says': 'Theorem 1 bounds the ratio by 2 through a potential.',
        'use': 'The potential carries over to the upper side.',
        **fields
    }


class StepsTest(fake_repo.TestCase):
    """The steps on the toy challenge, a bound with two sides."""

    # The predicate of its lower side: one whose value the worst case
    # exceeds, so that the two sides never meet.
    lower = 'RaisesLowerBound'

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        fake_repo.write_solvable(self.root, lower=self.lower)
        (self.root / 'agents' / 'roles' /
         f'{orchestrator.ROLE}.md').write_text('# Role: orchestrator\n')
        fake_repo.init_git(self.root)
        self.lean = solve_test.ProvedTheorems()
        self.solver = None
        self.decider = ScriptedOrchestrator([])
        self.planner = solve_test.ScriptedPlanner([])
        self.advisor = solve_test.ScriptedAdvisor([])
        self.search = ScriptedSearch([])
        self.lines = []

    def _agents(self):

        def play(argv, cwd, env, stdin):
            role = env['LOOPGT_ROLE']
            if role == orchestrator.ROLE:
                return self.decider(argv, cwd, env, stdin)
            if role == solve_literature.ROLE:
                return self.search(argv, cwd, env, stdin)
            if role != solve_planning.PLANNER_ROLE:
                return self.solver(argv, cwd, env, stdin)
            task = (cwd / env[run_record.RUN_DIR_ENV] / 'prompt.md').read_text()
            agent = self.advisor if 'This run advises:' in task else (
                self.planner)
            return agent(argv, cwd, env, stdin)

        return fake_repo.reporting(play)

    def solve(self, plans, decisions=None, **options) -> solve.SolveOutcome:
        """Runs the steps with a scripted Solver that follows ``plans``;
        with ``decisions``, an Orchestrator that gives them decides."""
        self.solver = solve_test.ScriptedSolver(self.lean, plans)
        if decisions is not None:
            self.decider = ScriptedOrchestrator(decisions)
            options.setdefault('orchestrator', True)
        options.setdefault('rounds', 1)
        options.setdefault('planning', False)
        return solve.solve(self.root,
                           'toy',
                           QUESTION,
                           solve.SolveOptions(**options),
                           environ=fake_repo.ENVIRON,
                           executor=self._agents(),
                           runner_factory=lambda env: self.lean,
                           git_runner=fake_repo.git_runner,
                           log=self.lines.append)

    def logged(self, words: str) -> bool:
        """Whether a line of the log holds the words."""
        return any(words in line for line in self.lines)

    def state(self) -> dict:
        """The record of the challenge."""
        return json.loads(solve.state_path(self.root, UNIT).read_text())


class DefaultPolicyTest(StepsTest):
    """The fixed order, as steps."""

    def test_a_round_and_the_stop_are_steps_of_the_default_policy(self):
        outcome = self.solve(BOTH)
        self.assertEqual(
            [(step['number'], step['round'], step['action'], step['by'])
             for step in outcome.steps],
            [(1, 1, 'solve_round', executor.DEFAULT),
             (2, 2, 'stop', executor.DEFAULT)])
        self.assertEqual(outcome.steps[0]['result'],
                         'round 1: lower: verified, 17/12; upper: verified, 2')
        self.assertEqual(
            outcome.ended, 'the 1 round(s) that the command gives the '
            'challenge from this commit are run')
        self.assertEqual(self.state()['steps'], list(outcome.steps))
        self.assertEqual(self.decider.tasks, [])

    def test_the_fixed_order_is_an_advisor_a_planner_and_the_round(self):
        self.advisor = solve_test.ScriptedAdvisor([{
            'notes': ['Build before you commit.'],
            'suggestions': []
        }])
        self.planner = solve_test.ScriptedPlanner([{
            'routes': [
                solve_test.route('lower', 'Cycles'),
                solve_test.route('upper', 'LP duality')
            ]
        }])
        outcome = self.solve(
            {
                'lower': [FAILED, {
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '2'
                }, {
                    'value': '9/5'
                }]
            },
            rounds=2,
            planning=True,
            advisor=True)
        self.assertEqual(
            [(step['round'], step['action']) for step in outcome.steps],
            [(1, 'solve_round'), (2, 'advise'), (2, 'plan'), (2, 'solve_round'),
             (3, 'stop')])
        self.assertEqual({step['by'] for step in outcome.steps},
                         {executor.DEFAULT})
        self.assertIn('left 1 note(s) on the process',
                      outcome.steps[1]['result'])
        self.assertEqual(
            outcome.steps[2]['result'],
            'a plan for the round: lower, Cycles; upper, LP '
            'duality')
        self.assertIn('Build before you commit.', self.solver.tasks['lower'][1])
        self.assertIn('Family: Cycles.', self.solver.tasks['lower'][1])

    def test_a_search_is_never_the_default_policys(self):
        outcome = self.solve(
            {
                'lower': [FAILED, FAILED],
                'upper': [FAILED, FAILED]
            }, rounds=2)
        self.assertNotIn('literature',
                         [step['action'] for step in outcome.steps])
        self.assertEqual(self.search.tasks, [])
        self.assertEqual(outcome.searches, ())

    def test_the_switch_pauses_the_task(self):
        executor.pause_file(self.root).parent.mkdir(exist_ok=True)
        executor.pause_file(self.root).write_text('')
        outcome = self.solve(BOTH)
        self.assertEqual((outcome.attempts, outcome.steps), ((), ()))
        self.assertIn('runs/PAUSED exists', outcome.ended)
        executor.pause_file(self.root).unlink()
        self.assertEqual(len(self.solve(BOTH).attempts), 2)


class OrchestratedTest(StepsTest):
    """The steps that an Orchestrator decides."""

    def test_it_splits_a_round_its_own_way(self):
        outcome = self.solve({'upper': [{
            'value': '2'
        }, {
            'value': '9/5'
        }]}, [
            decision('solve_round',
                     'The lower side is settled in print.',
                     sides=['upper', 'upper']),
            decision('stop', 'One round was what the cap pays for.')
        ],
                             rounds=3)
        self.assertEqual([attempt['side'] for attempt in outcome.attempts],
                         ['upper', 'upper'])
        self.assertEqual(sorted(outcome.best), ['upper'])
        self.assertEqual(outcome.best['upper']['value'], '9/5')
        self.assertEqual([
            (step['action'], step['by'], step['why']) for step in outcome.steps
        ], [('solve_round', executor.ORCHESTRATOR,
             'The lower side is settled in print.'),
            ('stop', executor.ORCHESTRATOR,
             'One round was what the cap pays for.')])
        self.assertEqual(outcome.steps[0]['arguments'],
                         {'sides': ['upper', 'upper']})
        self.assertEqual(outcome.ended, 'One round was what the cap pays for.')
        # Each decision is a run of its own, counted with the Solvers'.
        decided = [run for step in outcome.steps for run in step['runs']]
        self.assertEqual(len(decided), 2)
        self.assertTrue(set(decided) <= set(outcome.run_ids))
        for run_id in decided:
            self.assertIn(f'-{orchestrator.ROLE}-', run_id)
            self.assertTrue(
                (self.root / 'runs' / run_id / orchestrator.NAME).is_file())
        self.assertEqual(
            fake_repo.git(self.root, 'worktree', 'list').count('\n'), 0)

    def test_it_reads_the_digest_and_the_menu(self):
        self.solve({
            'lower': [FAILED],
            'upper': [{
                'value': '2'
            }]
        }, [decision('solve_round'), decision('stop')],
                   rounds=2)
        first, second = self.decider.tasks[0], self.decider.tasks[1]
        self.assertIn(f'Decide what happens next on `{UNIT}`.', first)
        self.assertIn('No attempt has been made yet.', first)
        self.assertIn('This is the first step of the task.', first)
        self.assertIn('*   Rounds: 0 run from this commit, 2 left of 2.', first)
        self.assertIn('## The menu', first)
        self.assertIn('*   `plan` (costs one run).', first)
        self.assertIn('*   `solve_round` (costs a round of runs).', first)
        self.assertIn(
            '`sides` (optional): a list of 1 to 2 of "lower", "upper".', first)
        self.assertIn('*   `stop` (costs nothing).', first)
        self.assertNotIn('`advise`', menu_of(first))
        self.assertNotIn('`literature`', menu_of(first))
        self.assertIn(f'Write your decision to {orchestrator.NAME}', first)
        # After a round in which an attempt did not hold.
        self.assertIn('`lower`, run', second)
        self.assertIn('`OBSTACLE`: the potential does not telescope', second)
        self.assertIn('*   The best `upper` so far: 2', second)
        self.assertIn('*   `advise` (costs one run).', second)
        self.assertIn('1.  Before round 1: `solve_round`, by the orchestrator.',
                      second)

    def test_it_may_stop_at_once(self):
        outcome = self.solve({}, [decision('stop', 'Nothing is within reach.')])
        self.assertEqual(outcome.attempts, ())
        self.assertEqual(outcome.ended, 'Nothing is within reach.')
        self.assertEqual(self.solver.tasks, {})
        self.assertEqual(self.state()['rounds'], 0)

    def test_what_is_not_on_the_menu_is_not_carried_out(self):
        outcome = self.solve(
            BOTH,
            [decision('deliver'),
             decision('solve_round', sides=['proof'])])
        # Two tries, and then the default policy decided the step.
        self.assertEqual(len(outcome.attempts), 2)
        step = outcome.steps[0]
        self.assertEqual((step['action'], step['by'], step['arguments']),
                         ('solve_round', executor.DEFAULT, {}))
        self.assertEqual(len(step['runs']), 2)
        self.assertIn('## The decision before', self.decider.tasks[1])
        self.assertIn('the action "deliver" is not on the menu',
                      self.decider.tasks[1])
        self.assertTrue(self.logged('"sides" takes lower, upper, not proof'))
        self.assertTrue(
            self.logged('the Orchestrator gave no decision on the menu'))

    def test_a_run_that_fails_leaves_the_step_to_the_default_policy(self):
        outcome = self.solve(BOTH, [None, 'no JSON'])
        self.assertEqual(len(outcome.attempts), 2)
        self.assertEqual(outcome.steps[0]['by'], executor.DEFAULT)
        self.assertTrue(self.logged('ended with status "failed"'))
        self.assertTrue(
            self.logged('cannot be read: the decision is no '
                        'object'))

    def test_a_plan_fixes_the_solvers_of_its_round(self):
        self.planner = solve_test.ScriptedPlanner([{
            'routes': [
                solve_test.route('upper', 'LP duality'),
                solve_test.route('upper', 'Search')
            ]
        }])
        outcome = self.solve({'upper': [{
            'value': '2'
        }, {
            'value': '9/5'
        }]}, [
            decision('plan', sides=['upper', 'upper']),
            decision('solve_round')
        ])
        self.assertEqual([step['action'] for step in outcome.steps],
                         ['plan', 'solve_round', 'stop'])
        self.assertIn('The scheduler would put 2 on `upper`',
                      self.planner.tasks[0])
        second = self.decider.tasks[1]
        self.assertIn(
            'Now: the round has a plan, which fixes its Solvers: upper, LP '
            'duality; upper, Search.', second)
        self.assertNotIn('`plan` (costs one run)', second)
        self.assertNotIn('`sides`', menu_of(second))
        self.assertEqual(
            sorted(attempt['family'] for attempt in outcome.attempts),
            ['LP duality', 'Search'])

    def test_a_plan_in_force_is_used_when_the_command_runs_again(self):
        self.planner = solve_test.ScriptedPlanner([{
            'routes': [
                solve_test.route('lower', 'Cycles'),
                solve_test.route('upper', 'LP duality')
            ]
        }])
        first = self.solve({}, [decision('plan'), decision('stop')])
        self.assertEqual(first.attempts, ())
        again = self.solve(BOTH, planning=True)
        self.assertEqual(len(self.planner.tasks), 1)
        self.assertEqual(
            sorted(attempt['family'] for attempt in again.attempts),
            ['Cycles', 'LP duality'])
        self.assertIn('Family: Cycles.', self.solver.tasks['lower'][0])

    def test_it_may_ask_an_advisor_that_the_options_left_out(self):
        self.advisor = solve_test.ScriptedAdvisor([{
            'notes': ['Build before you commit.'],
            'suggestions': []
        }])
        outcome = self.solve(
            {
                'lower': [FAILED, {
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '2'
                }, {
                    'value': '9/5'
                }]
            }, [
                decision('solve_round'),
                decision('advise'),
                decision('solve_round')
            ],
            rounds=2,
            advisor=False)
        self.assertEqual(
            [(step['action'], step['by']) for step in outcome.steps],
            [('solve_round', executor.ORCHESTRATOR),
             ('advise', executor.ORCHESTRATOR),
             ('solve_round', executor.ORCHESTRATOR),
             ('stop', executor.DEFAULT)])
        self.assertEqual(len(outcome.advice), 1)
        self.assertIn('Build before you commit.', self.solver.tasks['lower'][1])
        # An Advisor is asked once before a round.
        self.assertNotIn('`advise`', menu_of(self.decider.tasks[2]))

    def test_a_search_is_offered_once_the_attempts_stall(self):
        self.search = ScriptedSearch([{
            'conclusion': solve_literature.TECHNIQUE,
            'summary': 'A potential argument is in print.',
            'findings': [finding()]
        }])
        outcome = self.solve(
            {
                'lower': [FAILED, {
                    'value': '3/2'
                }],
                'upper': [FAILED, {
                    'value': '2'
                }]
            }, [
                decision('solve_round'),
                decision('literature', 'Both attempts met one obstacle.'),
                decision('solve_round')
            ],
            rounds=2)
        self.assertNotIn('`literature`', menu_of(self.decider.tasks[0]))
        self.assertIn('*   `literature` (costs one run).',
                      self.decider.tasks[1])
        # Its task is the digest of the task, and its findings reach the
        # digest and the Solvers, marked.
        self.assertIn(f'follow `{solve_literature.PROMPT}`',
                      self.search.tasks[0])
        self.assertIn('`OBSTACLE`: the potential does not telescope',
                      self.search.tasks[0])
        self.assertNotIn('`literature`', menu_of(self.decider.tasks[2]))
        self.assertIn('## What a literature search found',
                      self.decider.tasks[2])
        brief = self.solver.tasks['upper'][1]
        self.assertIn('What a search of the literature found', brief)
        self.assertIn(
            'A. Smith (2010), "A bound": Theorem 1 bounds the ratio by 2 '
            'through a potential. Use: The potential carries over to the '
            'upper side.', brief)
        self.assertIn('nobody checked what it says of them', brief)
        self.assertEqual(
            [(entry['round'], entry['conclusion'], entry['attempts'])
             for entry in outcome.searches],
            [(2, solve_literature.TECHNIQUE, 2)])
        self.assertIn(outcome.searches[0]['run_id'], outcome.run_ids)
        self.assertEqual(sorted(outcome.best), ['lower', 'upper'])
        self.assertEqual(inbox.entries(self.root), [])

    def test_a_question_found_answered_stops_the_task_for_a_person(self):
        self.search = ScriptedSearch([{
            'conclusion': solve_literature.ANSWERED,
            'summary': 'Smith proves the ratio is exactly 2.',
            'findings': [finding()]
        }])
        outcome = self.solve({
            'lower': [FAILED],
            'upper': [FAILED]
        }, [decision('solve_round'),
            decision('literature')],
                             rounds=3)
        self.assertEqual(
            [(step['action'], step['by']) for step in outcome.steps],
            [('solve_round', executor.ORCHESTRATOR),
             ('literature', executor.ORCHESTRATOR), ('stop', executor.DEFAULT)])
        self.assertIn('concludes "answered", which a person reads',
                      outcome.ended)
        self.assertEqual(len(outcome.attempts), 2)
        self.assertEqual(len(inbox.entries(self.root)), 1)
        text = (self.root / inbox.PATH).read_text()
        self.assertIn(f': {UNIT}\n', text)
        self.assertIn('Smith proves the ratio is exactly 2.', text)
        self.assertIn('The rounds of Solvers on the challenge are stopped.',
                      text)

    def test_what_a_search_wrote_badly_is_not_used(self):
        self.search = ScriptedSearch([{
            'conclusion': 'promising',
            'summary': 'Something.'
        }])
        outcome = self.solve(
            {
                'lower': [FAILED, FAILED],
                'upper': [FAILED, FAILED]
            }, [
                decision('solve_round'),
                decision('literature'),
                decision('solve_round')
            ],
            rounds=2)
        self.assertEqual(outcome.searches[0]['conclusion'], None)
        self.assertIn('is not used', outcome.steps[1]['result'])
        self.assertNotIn('What a search of the literature found',
                         self.solver.tasks['upper'][1])
        self.assertTrue(self.logged('"conclusion" is none of'))

    def test_the_cap_ends_an_orchestrated_task(self):
        # A run is 23 weighted tokens: the decision and the two Solvers of
        # the first round spend a cap of 60.
        outcome = self.solve(BOTH, [decision('solve_round')],
                             rounds=3,
                             budget=60)
        self.assertEqual(len(outcome.attempts), 2)
        self.assertEqual(outcome.steps[-1]['by'], executor.CAP)
        self.assertIn('the budget of 60 tokens is spent', outcome.ended)
        self.assertIn('used 69', outcome.ended)
        self.assertEqual(len(self.decider.tasks), 1)
        self.assertIn('Tokens: 0 of a cap of 60 used', self.decider.tasks[0])

    def test_its_runs_are_delivered_with_the_solution(self):
        outcome = self.solve(
            BOTH,
            [decision('solve_round'),
             decision('stop', 'Both sides hold.')],
            rounds=2)
        carried = solve_delivery.carried(self.root, outcome, [])
        decided = [run for step in outcome.steps for run in step['runs']]
        self.assertEqual(len(decided), 2)
        # With the first solution delivered: the decision of its round, and
        # the one that stopped the task.
        self.assertTrue(set(decided) <= set(carried['lower'].runs))
        self.assertFalse(set(decided) & set(carried['upper'].runs))
        self.assertEqual(carried['lower'].left_out, {})


class MeetingTest(StepsTest):
    """A bound whose two sides meet leaves nothing to prove."""

    lower = 'RaisesLowerBoundInLimit'

    def test_no_round_follows_the_one_that_made_them_meet(self):
        plans = {'lower': [{'value': '3/2'}], 'upper': [{'value': '3/2'}]}
        outcome = self.solve(plans, rounds=3)
        self.assertEqual(sorted(outcome.best), ['lower', 'upper'])
        self.assertEqual(len(outcome.attempts), 2)
        self.assertEqual(outcome.ended, 'the bounds meet, at 3/2')

    def test_sides_that_do_not_meet_get_their_rounds(self):
        outcome = self.solve(
            {
                'lower': [{
                    'value': '3/2'
                }, {
                    'value': '8/5'
                }],
                'upper': [{
                    'value': '2'
                }, {
                    'value': '9/5'
                }]
            },
            rounds=2)
        self.assertEqual(len(outcome.attempts), 4)

    def test_solutions_that_meet_on_main_start_no_run(self):
        for side in ('lower', 'upper'):
            scaffold.new_solution(self.root, QUESTION, side, '3/2', 'someone',
                                  'some-model')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Two solutions')
        outcome = self.solve({}, decisions=[], rounds=3)
        self.assertEqual((outcome.attempts, outcome.best), ((), {}))
        self.assertEqual(outcome.ended, 'the bounds meet, at 3/2')
        self.assertEqual(self.decider.tasks, [])


class DecideTest(StepsTest):
    """One decision that carries nothing out."""

    def decide(self, decisions, **options) -> dict:
        """Asks an Orchestrator that gives ``decisions`` once."""
        self.decider = ScriptedOrchestrator(decisions)
        self.solver = solve_test.ScriptedSolver(self.lean, {})
        return auto_solve.decide(self.root,
                                 QUESTION,
                                 solve.SolveOptions(**options),
                                 environ=fake_repo.ENVIRON,
                                 executor=self._agents(),
                                 git_runner=fake_repo.git_runner,
                                 log=self.lines.append)

    def test_it_shows_the_decision_beside_the_default_policys(self):
        found = self.decide(
            [decision('solve_round', 'Upper first.', sides=['upper'])],
            rounds=2)
        self.assertEqual(found['challenge'], UNIT)
        self.assertEqual(found['menu'], ['plan', 'solve_round', 'stop'])
        self.assertEqual(found['default']['action'], 'solve_round')
        self.assertEqual(
            found['orchestrator'], {
                'action': 'solve_round',
                'arguments': {
                    'sides': ['upper']
                },
                'why': 'Upper first.'
            })
        self.assertEqual(found['problems'], [])
        self.assertIn(f'-{orchestrator.ROLE}-', found['run_id'])
        # Nothing was carried out, and nothing is recorded but the run.
        self.assertEqual(self.solver.tasks, {})
        self.assertFalse(solve.state_path(self.root, UNIT).exists())
        self.assertEqual(
            fake_repo.git(self.root, 'branch', '--list', 'agent/*'), '')
        self.assertTrue(
            (self.root / 'runs' / found['run_id'] / 'run.json').is_file())

    def test_no_run_starts_while_the_switch_is_set(self):
        switch = executor.pause_file(self.root)
        switch.parent.mkdir(exist_ok=True)
        switch.write_text('')
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'runs/PAUSED exists'):
            self.decide([decision('solve_round', 'Go.')], rounds=2)
        self.assertEqual(self.decider.tasks, [])

    def test_it_says_why_a_decision_would_not_be_carried_out(self):
        found = self.decide([decision('deliver')], rounds=2)
        self.assertEqual(found['orchestrator']['action'], 'deliver')
        self.assertEqual(found['problems'], [
            'the action "deliver" is not on the menu (plan, solve_round, '
            'stop)'
        ])

    def test_nothing_to_decide_starts_no_run(self):
        found = self.decide([], rounds=0)
        self.assertEqual(found['menu'], ['stop'])
        self.assertEqual((found['run_id'], found['orchestrator']), (None, None))
        self.assertEqual(found['default']['action'], 'stop')
        self.assertEqual(self.decider.tasks, [])


if __name__ == '__main__':
    import unittest
    unittest.main()
