"""Tests for ``auto-paper --auto-solve``: the ``solve`` stage of a paper.

As in ``paper_test``, the pipelines and git are real and the gate runs
in-process after every merge; the agents, the Solver among them, and Lean
are stand-ins.
"""

import fractions
from unittest import mock

from loopgt.core import seal
from loopgt.core import solutions
from loopgt.pipelines import executor
from loopgt.pipelines import paper
from loopgt.pipelines import paper_record
from loopgt.pipelines import solve
from loopgt.pipelines import solve_delivery
from loopgt.pipelines import solve_planning
from loopgt.records import paper_runs
from loopgt.records import searched
from loopgt.records import unit_runs
from tests import fake_lean
from tests import fake_repo
from tests import fake_research
from tests.pipelines import paper_test
from tests.pipelines import solve_test

QUESTION = paper_test.QUESTION
SOLUTION = solutions.claim_name(QUESTION, 'lower', fractions.Fraction(17, 12))
THEOREM = f'{solutions.namespace("toy", SOLUTION)}.{solutions.THEOREM}'


class Lean:
    """The stand-in for Lean: it proves what ``proved.txt`` lists in the
    tree it runs in, and what the Solver proved, in any tree."""

    def __init__(self):
        self.solved = solve_test.ProvedTheorems()

    def __call__(self, command, cwd):
        return fake_lean.one_by_one(self._answer)(command, cwd)

    def _answer(self, command, cwd):
        if list(command[:2]) == ['lake', 'build']:
            return 0, ''
        listed = cwd / fake_repo.PROVED_FILE
        proved = listed.read_text().split() if listed.is_file() else []
        if fake_repo.checked_theorem(command) in proved:
            return 0, fake_repo.checked_output(command=command)
        return self.solved(command, cwd)


class AutoSolveTest(paper_test.PaperTestCase):
    """A paper with Solvers on its challenge, whose one side is lower."""

    def setUp(self):
        super().setUp()
        self.lean = Lean()

    def solve_paper(self,
                    plans,
                    gate=paper_test.gate,
                    planner=None,
                    advisor=None,
                    **options) -> paper.PaperOutcome:
        """Runs auto-paper with --auto-solve and a scripted Solver, and a
        scripted planner and a scripted Advisor if they are given."""
        self.agents.solver = fake_repo.reporting(
            solve_test.ScriptedSolver(self.lean.solved, plans))
        options.setdefault('source', 'papers/toy.pdf')
        options.setdefault('auto_solve', True)
        options.setdefault('solve_rounds', 1)
        # The challenge has one side, so one Solver a round.
        options.setdefault('solvers', 1)
        options.setdefault('planning', planner is not None)
        options.setdefault('advisor', advisor is not None)

        def agents(argv, cwd, env, stdin):
            # A planner is a Researcher whose task names its prompt; a
            # Solver's brief names that prompt too, with its route. An
            # Advisor is a Researcher too, and its task says what it does.
            task = (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text()
            researcher = env['LOOPGT_ROLE'] == solve_planning.PLANNER_ROLE
            agent = self.agents
            if researcher and 'This run advises:' in task:
                agent = advisor
            elif researcher and solve_planning.PROMPT in task:
                agent = planner
            return agent(argv, cwd, env, stdin)

        return paper.auto_paper(self.root,
                                'toy',
                                paper.PaperOptions(**options),
                                environ=fake_repo.ENVIRON,
                                executor=fake_repo.reporting(agents),
                                build_runner=self.lean,
                                git_runner=fake_repo.git_runner,
                                gate=gate,
                                log=self.lines.append,
                                runner_factory=lambda env: self.lean)

    def solution_runs(self, branch: str) -> list[dict]:
        """The record of runs of the solution on a branch."""
        return unit_runs.parse(
            self.git('show', f'{branch}:results/{SOLUTION}/runs.json'))

    def test_the_best_solution_is_merged_and_sealed_before_research(self):
        outcome = self.solve_paper(
            {'lower': [{
                'value': '17/12',
                'method': 'three players'
            }]})
        self.assertTrue(outcome.complete, outcome.stopped)
        expected = [
            'setup toy', 'calibrate toy', 'survey toy',
            f'challenge toy@{QUESTION}', f'solve toy:{SOLUTION}',
            f'seal toy:{SOLUTION}', f'research toy:{paper_test.CLAIM}',
            f'seal toy:{paper_test.CLAIM}', 'index'
        ]
        self.assertEqual(self.stages(outcome.branch), expected)
        self.assertEqual(self.status(SOLUTION), 'verified')
        self.assertEqual(seal.level(self.root, f'toy:{SOLUTION}'), seal.AGENT)
        # The solve stage holds, in one commit, the solution's files and
        # the record of its runs, with the published files of its Solver.
        merge = self.git('log', '--merges', '--format=%H',
                         f'--grep=solve toy:{SOLUTION}', outcome.branch)
        self.assertEqual(
            self.git('rev-list', '--count', f'{merge}^1..{merge}^2'), '1')
        run_id, = (
            entry['run_id'] for entry in self.solution_runs(outcome.branch))
        files = self.git('diff', '--name-only', f'{merge}^1', merge).split()
        self.assertEqual(
            sorted(files),
            sorted([
                f'domains/toy/claims/{SOLUTION}.json',
                f'lean/LoopGT/Domains/Toy/Claims/'
                f'{solutions.camel_case(SOLUTION)}.lean',
                f'lean/LoopGT/Domains/Toy/Claims/'
                f'{solutions.camel_case(SOLUTION)}/Proof.lean',
                f'results/{SOLUTION}/claim.md',
                f'results/{SOLUTION}/result.json',
                f'results/{SOLUTION}/runs.json',
                f'results/{SOLUTION}/runs/{run_id}/output.txt',
                f'results/{SOLUTION}/runs/{run_id}/prompt.md',
                f'results/{SOLUTION}/runs/{run_id}/run.json',
                f'results/{SOLUTION}/summary.md',
            ]))
        # No later solution of the challenge takes that run along.
        self.assertEqual(solve_delivery.delivered(self.root, f'toy@{QUESTION}'),
                         [run_id])
        # No Solver's branch or work tree is left.
        self.assertEqual(
            sorted(self.git('branch', '--format=%(refname:short)').split()),
            ['main', outcome.branch])
        self.assertEqual(self.git('worktree', 'list').count('\n'), 0)
        # The whole pull request passes every check of the gate.
        base = self.git('merge-base', 'main', outcome.branch)
        self.assertEqual(
            paper_test.gate(self.root, base, 'HEAD', outcome.branch,
                            paper_record.GATE_MODULES), [])
        self.assertIn(
            f'Solution `{SOLUTION}` of `{QUESTION}`: the lower 17/12, sealed',
            outcome.report)
        record = self.paper_record(outcome.branch)
        self.assertTrue(record['options']['auto_solve'])
        stage = [
            s for s in record['stages'] if s['line'] == f'solve toy:{SOLUTION}'
        ][0]
        self.assertTrue(stage['merged'])
        self.assertEqual(stage['runs'], [run_id])

    def test_a_direction_without_a_verified_solution_is_reported(self):
        outcome = self.solve_paper({
            'lower': [{
                'value': '17/12',
                'proves': False,
                'obstacle': 'the case of four players',
                'searched': 'three players; exhaustive; nothing above 17/12'
            }]
        })
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertNotIn(f'solve toy:{SOLUTION}', self.stages(outcome.branch))
        self.assertIn(
            f'`{QUESTION}`, lower: no verified solution in 1 attempt(s) on the '
            'challenge; the last obstacle: the case of four players',
            outcome.report)
        self.assertIn(
            'searched without success (reported, not verified): three '
            'players; exhaustive; nothing above 17/12', outcome.report)
        record = self.paper_record(outcome.branch)
        lines = [s['line'] for s in record['stages'] if not s['merged']]
        self.assertIn(f'solve toy@{QUESTION}', lines)
        # What was searched is in the record of the paper, with its run.
        found, = record['searched']
        self.assertEqual((found['challenge'], found['side'], found['text']),
                         (f'toy@{QUESTION}', 'lower',
                          'three players; exhaustive; nothing above 17/12'))
        self.assertIn(found['run_id'],
                      [run['entry']['run_id'] for run in record['runs']])

    def test_a_planned_round_is_recorded_with_its_planner(self):
        planner = solve_test.ScriptedPlanner([{
            'routes': [
                solve_test.route('lower', 'Cycles'),
                solve_test.route('lower', 'Search')
            ]
        }])
        # Two Solvers on the one side of the challenge: a round with a plan.
        outcome = self.solve_paper(
            {
                'lower': [{
                    'value': '17/12'
                }, {
                    'value': '4/3',
                    'searched': 'two players; exhaustive; nothing above 4/3'
                }]
            },
            planner=planner,
            solvers=2)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(len(planner.tasks), 1)
        self.assertIn(f'solve toy:{SOLUTION}', self.stages(outcome.branch))
        record = self.paper_record(outcome.branch)
        self.assertTrue(record['options']['planning'])
        # The planner's run is the challenge's, with the attempt that lost.
        runs = {
            run['entry']['run_id']: (run['stage'], run['entry']['role'])
            for run in record['runs']
            if run['stage'].startswith('solve ')
        }
        self.assertEqual(sorted(runs.values()),
                         [(f'solve toy:{SOLUTION}', 'solver'),
                          (f'solve toy@{QUESTION}', 'researcher'),
                          (f'solve toy@{QUESTION}', 'solver')])
        # The solution carries the three of them, the planner first, and
        # what the attempt that lost said it searched.
        carried = self.solution_runs(outcome.branch)
        self.assertEqual([entry['role'] for entry in carried],
                         ['researcher', 'solver', 'solver'])
        self.assertEqual({entry['run_id'] for entry in carried}, set(runs))
        said, = searched.parse(
            self.git('show',
                     f'{outcome.branch}:results/{SOLUTION}/searched.json'))
        self.assertEqual(
            (said['side'], said['text']),
            ('lower', 'two players; exhaustive; nothing above 4/3'))
        self.assertEqual(record['searched'], [said])
        base = self.git('merge-base', 'main', outcome.branch)
        self.assertEqual(
            paper_test.gate(self.root, base, 'HEAD', outcome.branch,
                            paper_record.GATE_MODULES), [])

    def test_an_advised_round_is_recorded_with_its_advisor(self):
        advisor = solve_test.ScriptedAdvisor([{
            'notes': ['Import only what the proof uses.']
        }])
        # The first attempt does not hold, so the second round has an
        # Advisor, and its Solver the note.
        outcome = self.solve_paper(
            {'lower': [{
                'value': '4/3',
                'proves': False
            }, {
                'value': '17/12'
            }]},
            advisor=advisor,
            solve_rounds=2)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(len(advisor.tasks), 1)
        self.assertIn(f'solve toy:{SOLUTION}', self.stages(outcome.branch))
        record = self.paper_record(outcome.branch)
        self.assertTrue(record['options']['advisor'])
        # The Advisor's run is the challenge's, with the attempt that failed.
        runs = {
            run['entry']['run_id']: (run['stage'], run['entry']['role'])
            for run in record['runs']
            if run['stage'].startswith('solve ')
        }
        self.assertEqual(sorted(runs.values()),
                         [(f'solve toy:{SOLUTION}', 'solver'),
                          (f'solve toy@{QUESTION}', 'researcher'),
                          (f'solve toy@{QUESTION}', 'solver')])
        # The solution carries the three of them, the Advisor first.
        carried = self.solution_runs(outcome.branch)
        self.assertEqual([entry['role'] for entry in carried],
                         ['researcher', 'solver', 'solver'])
        self.assertEqual({entry['run_id'] for entry in carried}, set(runs))
        base = self.git('merge-base', 'main', outcome.branch)
        self.assertEqual(
            paper_test.gate(self.root, base, 'HEAD', outcome.branch,
                            paper_record.GATE_MODULES), [])

    def test_until_solve_stops_before_research(self):
        outcome = self.solve_paper({'lower': [{
            'value': '17/12'
        }]},
                                   until=paper.SOLVE)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertNotIn(f'research toy:{paper_test.CLAIM}',
                         self.stages(outcome.branch))
        self.assertIn(f'seal toy:{SOLUTION}', self.stages(outcome.branch))

    def test_without_auto_solve_no_solver_runs(self):
        outcome = self.solve_paper({}, auto_solve=False)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertNotIn('solver', self.agents.roles)

    def test_sides_that_cross_stop_the_paper(self):
        crossing = solve.SolveOutcome(challenge=f'toy@{QUESTION}',
                                      best={},
                                      attempts=(),
                                      crossing='the sides cross',
                                      run_ids=())
        with mock.patch.object(solve, 'solve', return_value=crossing):
            outcome = self.solve_paper({})
        self.assertFalse(outcome.complete)
        self.assertIn('the sides cross', outcome.stopped)
        state = paper_record.read_state(self.root, outcome.branch)
        self.assertEqual(state.solved[0]['crossing'], 'the sides cross')

    def test_a_solve_stage_that_stopped_halfway_goes_on(self):
        # The invocation of auto-paper, whose merge stops halfway once.
        invocation = paper._Paper  # pylint: disable=protected-access
        merge = invocation.merge
        stopped = []

        def interrupted(self_, side, line, subject):
            if line.startswith('solve ') and not stopped:
                stopped.append(line)
                raise KeyboardInterrupt
            return merge(self_, side, line, subject)

        with mock.patch.object(invocation, 'merge', interrupted):
            with self.assertRaises(KeyboardInterrupt):
                self.solve_paper({'lower': [{'value': '17/12'}]})
        outcome = self.solve_paper({}, source=None)
        self.assertTrue(outcome.complete, outcome.stopped)
        stages = self.stages(outcome.branch)
        self.assertEqual(stages.count(f'solve toy:{SOLUTION}'), 1)
        self.assertIn(f'seal toy:{SOLUTION}', stages)
        self.assertEqual(self.status(SOLUTION), 'verified')
        # The solution that the second run delivered has its record too.
        run_id, = (
            entry['run_id'] for entry in self.solution_runs(outcome.branch))
        self.assertEqual(solve_delivery.delivered(self.root, f'toy@{QUESTION}'),
                         [run_id])

    def test_rounds_that_the_switch_stopped_go_on_in_the_next_run(self):
        switch = executor.pause_file(self.root)

        class Lines(list):
            """The log, which makes the switch when the first round
            starts: the round runs to its end, and nothing follows it."""

            def append(self, line):
                super().append(line)
                if ': round 1, ' in line:
                    switch.parent.mkdir(exist_ok=True)
                    switch.write_text('')

        self.lines = Lines()
        first = solutions.claim_name(QUESTION, 'lower',
                                     fractions.Fraction(4, 3))
        outcome = self.solve_paper({'lower': [{
            'value': '4/3'
        }]},
                                   solve_rounds=2)
        self.assertFalse(outcome.complete)
        self.assertIn('runs/PAUSED exists', outcome.stopped)
        # Nothing of the challenge is delivered while its rounds are open.
        self.assertFalse(
            any(
                line.startswith('solve ')
                for line in self.stages(outcome.branch)))
        switch.unlink()
        self.lines = []
        outcome = self.solve_paper({'lower': [{
            'value': '17/12'
        }]},
                                   source=None,
                                   solve_rounds=2)
        self.assertTrue(outcome.complete, outcome.stopped)
        stages = self.stages(outcome.branch)
        self.assertIn(f'solve toy:{SOLUTION}', stages)
        self.assertNotIn(f'solve toy:{first}', stages)
        # The run of the first round is the challenge's: what it verified
        # was beaten, and no stage has its claim.
        runs = sorted(run['stage']
                      for run in self.paper_record(outcome.branch)['runs']
                      if run['stage'].startswith('solve '))
        self.assertEqual(runs,
                         [f'solve toy:{SOLUTION}', f'solve toy@{QUESTION}'])

    def test_a_solve_stage_that_fails_the_gate_stays_aside(self):

        def refusing(root, base, head, branch, modules):
            if f'solve toy:{SOLUTION}' in self.git('log', '-1', '--format=%B',
                                                   head):
                return ['review_gate: FAIL: refused here']
            return paper_test.gate(root, base, head, branch, modules)

        outcome = self.solve_paper({'lower': [{
            'value': '17/12'
        }]},
                                   gate=refusing)
        self.assertFalse(outcome.complete)
        self.assertIn('fails the checks of the gate', outcome.stopped)
        # A solution aside is not a claim among the results.
        results = outcome.report.split('## Do the results matter?')[1].split(
            '## What the machines checked')[0]
        self.assertNotIn('left aside on', results)
        outcome = self.solve_paper({}, source=None)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertNotIn(f'solve toy:{SOLUTION}', self.stages(outcome.branch))
        state = paper_record.read_state(self.root, outcome.branch)
        self.assertIn('fails the checks of the gate', state.left[-1]['why'])
        self.assertEqual(state.solved[0]['pending'], [])
        self.assertFalse(
            self.git('branch', '--list', 'agent/solve-*',
                     '--format=%(refname)'))

    def test_crossing_sides_stop_the_paper_until_it_runs_without_solvers(self):
        crossing = solve.SolveOutcome(challenge=f'toy@{QUESTION}',
                                      best={},
                                      attempts=(),
                                      crossing='the sides cross',
                                      run_ids=())
        with mock.patch.object(solve, 'solve', return_value=crossing):
            self.solve_paper({})
        again = self.solve_paper({}, source=None)
        self.assertFalse(again.complete)
        self.assertIn('the sides cross', again.stopped)
        self.assertIn('without --auto-solve', again.stopped)
        done = self.solve_paper({}, source=None, auto_solve=False)
        self.assertTrue(done.complete, done.stopped)

    def test_solvers_wait_for_a_research_round_in_progress(self):
        self.agents = paper_test.Agents(researcher=fake_research.InOrder(
            fake_research.InterruptedResearcher(),
            fake_research.ScriptedResearcher(
                reviews=[('APPROVE', 'INCREMENTAL')], namespaced=True)))
        stopped = self.solve_paper({}, auto_solve=False)
        self.assertIn('did not end', stopped.stopped)
        plans = {'lower': [{'value': '17/12'}]}
        # The round goes on from its branch, and no Solver starts.
        outcome = self.solve_paper(plans, source=None)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(outcome.merged,
                         (f'research toy:{paper_test.CLAIM}',
                          f'seal toy:{paper_test.CLAIM}', 'index'))
        self.assertNotIn('solver', self.agents.roles)
        self.assertTrue(
            any('"research toy" is in progress' in line for line in self.lines),
            self.lines)
        # The next run solves the challenge.
        outcome = self.solve_paper(plans, source=None)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertIn(f'seal toy:{SOLUTION}', self.stages(outcome.branch))
        self.assertEqual(self.status(SOLUTION), 'verified')

    def test_a_record_from_before_auto_solve_is_still_well_formed(self):
        outcome = self.solve_paper({'lower': [{'value': '17/12'}]})
        record = self.paper_record(outcome.branch)
        for key in ('auto_solve', 'solvers', 'solve_rounds', 'survey',
                    'planning', 'advisor', 'orchestrator'):
            del record['options'][key]
        self.assertNotIn('searched', record)
        name = paper_runs.path('toy', outcome.branch)
        self.assertEqual(paper_runs.problems(record, name), [])
        record['options']['solvers'] = 2
        self.assertNotEqual(paper_runs.problems(record, name), [])
