"""Tests for loopgt.pipelines.batch: a batch of questions as a task of the
executor.

The work on a question and the sealing are stand-ins here, except in
``OneQuestionTest``, where the toy challenge goes through ``auto_solve``
with a scripted Solver, as in ``auto_solve_test``.
"""

import dataclasses
import json
import shutil
import unittest
from unittest import mock

from loopgt.pipelines import actions
from loopgt.pipelines import auto_solve
from loopgt.pipelines import batch
from loopgt.pipelines import budget
from loopgt.pipelines import delivery
from loopgt.pipelines import executor
from loopgt.pipelines import inbox
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import solve
from tests import fake_repo
from tests.ci import lock_fixture
from tests.pipelines import solve_test

QUESTIONS = ('first', 'second', 'third')


def solved(question: str, value: str | None = '2', runs=None, url=None):
    """What the work on a question came to: one solution on the upper
    side, or none without a value."""
    found = ()
    if value is not None:
        found = (auto_solve.SolutionDelivered(
            side='upper',
            claim=f'{question}_upper_{value}',
            value=value,
            branch=f'agent/solve-{question}',
            commit='c' * 40,
            delivered=delivery.Delivered(branch=f'agent/solve-{question}',
                                         pull_request=url)),)
    return auto_solve.AutoSolveOutcome(challenge=f'toy@{question}',
                                       attempts=2,
                                       crossing='',
                                       solutions=found,
                                       run_ids=tuple(runs or
                                                     (f'run-{question}',)),
                                       ended='the 2 round(s) are run')


class _Case(fake_repo.TestCase):
    """A batch with stand-ins for the work on a question."""

    def setUp(self):
        super().setUp()
        fake_repo.init_git(self.root)
        self.lines = []
        # What each run of the batch used, in weighted tokens.
        self.tokens = {}
        self.solving = mock.Mock(
            side_effect=lambda root, question, *_, **__: solved(question))
        self.sealing = mock.Mock(
            return_value=seal_solutions.SealSolutionsOutcome())
        self.asked = []
        patches = (
            mock.patch.object(auto_solve, 'auto_solve', self.solving),
            mock.patch.object(seal_solutions, 'seal_solutions', self.sealing),
            mock.patch.object(
                budget, 'spent', lambda root, runs: float(
                    sum(self.tokens.get(run, 0) for run in runs))),
        )
        for patch in patches:
            patch.start()
            self.addCleanup(patch.stop)

    def run_batch(self, decisions=None, **options) -> batch.BatchOutcome:
        """Runs a batch; with ``decisions``, an Orchestrator gives them in
        turn."""
        options.setdefault('questions', QUESTIONS)
        if decisions is not None:
            options['orchestrator'] = True
            script = list(decisions)

            def ask(digest, menu, wrong):
                self.asked.append((digest, actions.names(menu), list(wrong)))
                if not script:
                    return None, None
                return f'decision-{len(self.asked)}', script.pop(0)

            patch = mock.patch.object(batch.orchestrator,
                                      'asker',
                                      return_value=ask)
            patch.start()
            self.addCleanup(patch.stop)
        return batch.auto_batch(self.root,
                                batch.BatchOptions(**options),
                                environ=fake_repo.ENVIRON,
                                git_runner=fake_repo.git_runner,
                                log=self.lines.append)

    def worked_on(self) -> list[str]:
        """The questions whose work started, in order."""
        return [call.args[1] for call in self.solving.call_args_list]

    def inbox(self) -> list[str]:
        """The entries of the inbox, each with its lines."""
        path = self.root / inbox.PATH
        if not path.is_file():
            return []
        return path.read_text().split('\n## ')[1:]


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class BatchTest(_Case):
    """The questions of a batch, its cap and its record."""

    def test_the_default_policy_takes_the_batch_in_its_order(self):
        outcome = self.run_batch()
        self.assertEqual(self.worked_on(), list(QUESTIONS))
        self.assertEqual(outcome.left, ())
        self.assertEqual(
            [(step['action'], step['by']) for step in outcome.steps],
            [('solve', executor.DEFAULT)] * 3 + [('stop', executor.DEFAULT)])
        self.assertEqual(outcome.ended,
                         'every question of the batch was worked on')
        self.assertEqual(outcome.tasks['second']['solutions'][0]['unit'],
                         'toy:second_upper_2')

    def test_the_record_is_kept_and_a_second_start_repeats_nothing(self):
        first = self.run_batch()
        record = json.loads(batch.state_path(self.root, first.name).read_text())
        self.assertEqual(sorted(record['tasks']), sorted(QUESTIONS))
        self.assertEqual(len(record['steps']), 4)
        second = self.run_batch()
        self.assertEqual(self.worked_on(), list(QUESTIONS))
        self.assertEqual(second.name, first.name)
        self.assertEqual(len(second.steps), 5)

    def test_the_name_of_a_batch_does_not_depend_on_its_order(self):
        self.assertEqual(batch.batch_name(QUESTIONS),
                         batch.batch_name(QUESTIONS[::-1]))
        self.assertNotEqual(batch.batch_name(QUESTIONS),
                            batch.batch_name(QUESTIONS[:2]))
        self.assertEqual(self.run_batch(name='tonight').name, 'tonight')

    def test_a_question_gets_what_is_left_of_the_cap(self):
        self.tokens = {'run-first': 60, 'run-second': 60}
        outcome = self.run_batch(cap=100.0)
        budgets = [
            call.args[2].scheduler.budget
            for call in self.solving.call_args_list
        ]
        self.assertEqual(budgets, [100.0, 40.0])
        self.assertEqual(outcome.left, ('third',))
        self.assertEqual(outcome.steps[-1]['by'], executor.CAP)
        self.assertEqual(outcome.used, 120.0)

    def test_the_cap_counts_over_every_start_of_the_command(self):
        self.tokens = {'run-first': 60, 'run-second': 60}
        self.run_batch(cap=100.0)
        again = self.run_batch(cap=100.0)
        self.assertEqual(self.worked_on(), ['first', 'second'])
        self.assertEqual(again.left, ('third',))

    def test_without_a_cap_a_question_has_no_budget(self):
        self.run_batch(questions=('first',))
        self.assertIsNone(self.solving.call_args.args[2].scheduler.budget)

    def test_a_question_that_fails_is_set_aside_and_the_batch_goes_on(self):

        def work(_root, question, *_, **__):
            if question == 'second':
                raise pipeline.PipelineError('toy@second is not calibrated')
            return solved(question)

        self.solving.side_effect = work
        outcome = self.run_batch()
        self.assertEqual(self.worked_on(), list(QUESTIONS))
        self.assertEqual(outcome.tasks['second'],
                         {'failed': 'toy@second is not calibrated'})
        self.assertIn('solutions', outcome.tasks['third'])
        self.assertEqual(len(self.inbox()), 1)
        self.assertIn('toy@second is not calibrated', self.inbox()[0])

    def test_a_question_without_a_solution_is_done_too(self):
        self.solving.side_effect = (
            lambda root, question, *_, **__: solved(question, value=None))
        outcome = self.run_batch(questions=('first',))
        self.assertEqual(outcome.tasks['first']['solutions'], [])
        self.assertEqual(outcome.steps[0]['result'],
                         'first: no solution after 2 attempt(s)')
        self.assertEqual(outcome.waiting, ())

    def test_sides_that_cross_reach_the_inbox(self):
        self.solving.side_effect = None
        self.solving.return_value = auto_solve.AutoSolveOutcome(
            challenge='toy@first', attempts=2, crossing='2 is below 17/12')
        outcome = self.run_batch(questions=('first',))
        self.assertEqual(outcome.steps[0]['result'],
                         'first: not delivered: 2 is below 17/12')
        self.assertIn('cannot both hold', self.inbox()[0])

    def test_the_merge_mode_reaches_the_work_on_each_question(self):
        self.solving.side_effect = (lambda root, question, *_, **__: solved(
            question, url=f'https://github.com/o/r/pull/{len(question)}'))
        self.run_batch(questions=('first',),
                       solving=auto_solve.AutoSolveOptions(
                           deliver=delivery.PR, merge=delivery.MERGE_WAIT))
        self.assertEqual(self.solving.call_args.args[2].merge,
                         delivery.MERGE_WAIT)
        entry = self.inbox()[0]
        self.assertIn('https://github.com/o/r/pull/5', entry)
        self.assertIn('hold', entry)

    def test_a_pull_request_that_merges_by_itself_leaves_no_entry(self):
        self.solving.side_effect = (lambda root, question, *_, **__: solved(
            question, url='https://github.com/o/r/pull/5'))
        self.run_batch(questions=('first',),
                       solving=auto_solve.AutoSolveOptions(deliver=delivery.PR))
        self.assertEqual(self.inbox(), [])

    def test_the_pause_switch_ends_the_batch_where_it_is(self):
        pause = executor.pause_file(self.root)
        pause.parent.mkdir(parents=True, exist_ok=True)
        pause.write_text('')
        outcome = self.run_batch()
        self.assertTrue(outcome.paused)
        self.assertEqual(self.worked_on(), [])
        self.assertEqual(outcome.left, QUESTIONS)

    def test_a_question_that_the_switch_stopped_is_not_done(self):

        def work(_root, question, *_, **__):
            if len(self.solving.call_args_list) == 1:
                executor.pause_file(self.root).parent.mkdir(parents=True,
                                                            exist_ok=True)
                executor.pause_file(self.root).write_text('')
                return dataclasses.replace(solved(question, value='3'),
                                           paused=True)
            return solved(question)

        self.solving.side_effect = work
        first = self.run_batch()
        self.assertTrue(first.paused)
        self.assertEqual(first.left, QUESTIONS)
        self.assertEqual(first.steps[0]['result'],
                         'first: paused, its rounds are not over')
        executor.pause_file(self.root).unlink()
        second = self.run_batch()
        self.assertEqual(self.worked_on(),
                         ['first', 'first', 'second', 'third'])
        self.assertEqual(second.left, ())
        # What the stopped start delivered is still the batch's.
        self.assertEqual(
            [found['unit'] for found in second.tasks['first']['solutions']],
            ['toy:first_upper_3', 'toy:first_upper_2'])

    def test_a_batch_names_each_question_once(self):
        for questions in ((), ('first', 'first')):
            with self.subTest(questions=questions):
                with self.assertRaisesRegex(pipeline.PipelineError,
                                            'each one once'):
                    self.run_batch(questions=questions)

    def test_a_cap_is_above_zero(self):
        with self.assertRaisesRegex(pipeline.PipelineError, 'above 0'):
            self.run_batch(cap=0.0)

    def test_it_does_not_start_inside_an_agents_run(self):
        with self.assertRaisesRegex(pipeline.PipelineError, 'never an agent'):
            batch.auto_batch(self.root,
                             batch.BatchOptions(QUESTIONS),
                             environ={
                                 **fake_repo.ENVIRON, 'LOOPGT_RUN_DIR': 'x'
                             },
                             git_runner=fake_repo.git_runner,
                             log=self.lines.append)

    def test_it_starts_on_main(self):
        fake_repo.git(self.root, 'switch', '-q', '-c', 'agent/other')
        with self.assertRaisesRegex(pipeline.PipelineError, 'on main'):
            self.run_batch()


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class UnfinishedTest(_Case):
    """Questions whose work a start did not finish."""

    def test_the_runs_of_a_question_that_fails_count_for_the_cap(self):

        def work(_root, question, *_, started=None, **__):
            if question == 'first':
                # Its Solvers ran, and then the delivery failed.
                started += ['run-a', 'run-b']
                raise delivery.DeliveryError('gh pr create failed')
            return solved(question)

        self.solving.side_effect = work
        self.tokens = {'run-a': 30, 'run-b': 30}
        outcome = self.run_batch(questions=('first', 'second'), cap=100.0)
        self.assertEqual(outcome.used, 60.0)
        self.assertEqual(self.solving.call_args.args[2].scheduler.budget, 40.0)
        record = json.loads(
            batch.state_path(self.root, outcome.name).read_text())
        self.assertEqual(record['run_ids'], ['run-a', 'run-b', 'run-second'])

    def test_a_new_start_takes_up_what_was_set_aside(self):
        failing = ['second']

        def work(_root, question, *_, **__):
            if question in failing:
                raise pipeline.PipelineError('no network')
            return solved(question)

        self.solving.side_effect = work
        outcome = self.run_batch()
        # Set aside, it is not tried twice in one start, and it is not done.
        self.assertEqual(self.worked_on(), list(QUESTIONS))
        self.assertEqual(outcome.left, ('second',))
        failing.clear()
        again = self.run_batch()
        self.assertEqual(self.worked_on(), [*QUESTIONS, 'second'])
        self.assertEqual(again.left, ())
        self.assertNotIn('failed', again.tasks['second'])

    def test_a_question_that_fails_keeps_what_it_had_delivered(self):
        switch = executor.pause_file(self.root)

        def stopped(_root, question, *_, **__):
            # The switch appears during its rounds; one solution holds.
            switch.parent.mkdir(exist_ok=True)
            switch.write_text('')
            return dataclasses.replace(solved(question), paused=True)

        self.solving.side_effect = stopped
        self.run_batch(questions=('first',))
        switch.unlink()
        self.solving.side_effect = pipeline.PipelineError('no network')
        outcome = self.run_batch(questions=('first',))
        self.assertEqual(outcome.tasks['first']['failed'], 'no network')
        self.assertEqual(
            [found['unit'] for found in outcome.tasks['first']['solutions']],
            ['toy:first_upper_2'])
        self.assertEqual(outcome.waiting, ('toy:first_upper_2',))

    def test_a_question_that_the_cap_cut_short_is_not_done(self):
        self.solving.side_effect = lambda root, question, *_, **__: (
            dataclasses.replace(solved(question, value=None), capped=True))
        self.tokens = {'run-first': 50}
        outcome = self.run_batch(questions=('first', 'second'), cap=40.0)
        self.assertEqual(self.worked_on(), ['first'])
        self.assertEqual(outcome.left, ('first', 'second'))
        self.assertIn('the cap ended its rounds', outcome.steps[0]['result'])
        # With a cap for what follows, a new start goes on with it.
        self.solving.side_effect = (
            lambda root, question, *_, **__: solved(question))
        again = self.run_batch(questions=('first', 'second'), cap=4000.0)
        self.assertEqual(self.worked_on(), ['first', 'first', 'second'])
        self.assertEqual(again.left, ())

    def test_it_starts_on_a_clean_work_tree(self):
        (self.root / 'left.txt').write_text('an edit\n')
        with self.assertRaisesRegex(delivery.DeliveryError,
                                    'uncommitted changes'):
            self.run_batch()
        self.solving.assert_not_called()


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class SealTest(_Case):
    """The seal of what a batch delivered."""

    def test_no_seal_unless_the_batch_seals(self):
        outcome = self.run_batch()
        self.sealing.assert_not_called()
        self.assertEqual(len(outcome.waiting), 3)

    def test_the_default_policy_seals_once_at_the_end(self):
        self.sealing.return_value = seal_solutions.SealSolutionsOutcome(
            sealed=('toy:first_upper_2', 'toy:second_upper_2'),
            delivered=delivery.Delivered(branch='seal/solutions-1'))
        outcome = self.run_batch(seal=True)
        self.assertEqual([step['action'] for step in outcome.steps],
                         ['solve', 'solve', 'solve', 'seal', 'stop'])
        self.sealing.assert_called_once()
        self.assertEqual(
            self.sealing.call_args.kwargs['claims'],
            ['toy:first_upper_2', 'toy:second_upper_2', 'toy:third_upper_2'])
        self.assertEqual(outcome.sealed,
                         ('toy:first_upper_2', 'toy:second_upper_2'))
        self.assertEqual(outcome.waiting, ('toy:third_upper_2',))
        self.assertEqual(
            outcome.steps[3]['result'],
            'sealed 2, 1 not merged yet, the seal is on seal/solutions-1')
        self.assertTrue(
            any('The seal of 2 solution(s) of the batch is on '
                'seal/solutions-1' in entry for entry in self.inbox()))
        entry = self.inbox()[0]
        self.assertIn('toy:third_upper_2', entry)
        self.assertIn('redeliver', entry)

    def test_a_second_start_seals_what_was_merged_since(self):
        self.run_batch(seal=True)
        self.sealing.return_value = seal_solutions.SealSolutionsOutcome(
            sealed=('toy:first_upper_2', 'toy:second_upper_2',
                    'toy:third_upper_2'))
        outcome = self.run_batch(seal=True)
        self.assertEqual(self.sealing.call_count, 2)
        self.assertEqual(outcome.waiting, ())
        self.assertEqual([step['action'] for step in outcome.steps[-2:]],
                         ['seal', 'stop'])
        third = self.run_batch(seal=True)
        self.assertEqual(self.sealing.call_count, 2)
        self.assertEqual(third.steps[-1]['action'], 'stop')

    def test_a_solution_that_someone_else_sealed_does_not_wait(self):
        with mock.patch.object(
                batch.seal, 'level', lambda root, unit: batch.seal.AGENT
                if unit == 'toy:first_upper_2' else batch.seal.DRAFT):
            outcome = self.run_batch(seal=True)
        self.assertEqual(self.sealing.call_args.kwargs['claims'],
                         ['toy:second_upper_2', 'toy:third_upper_2'])
        self.assertNotIn('toy:first_upper_2', outcome.waiting)

    def test_a_seal_that_cannot_be_made_is_set_aside(self):
        # With a delivery that pushes, main is brought up to date first;
        # this repository has no remote, so that fails.
        solving = auto_solve.AutoSolveOptions(deliver=delivery.PUSH)
        outcome = self.run_batch(questions=('first',),
                                 seal=True,
                                 solving=solving)
        self.sealing.assert_not_called()
        self.assertEqual([step['action'] for step in outcome.steps],
                         ['solve', 'seal', 'stop'])
        self.assertTrue(outcome.steps[1]['result'].startswith('not sealed: '))
        self.assertEqual(outcome.waiting, ('toy:first_upper_2',))
        self.assertTrue(
            any('could not seal 1 solution(s)' in entry
                for entry in self.inbox()))

    def test_a_seal_that_leaves_changes_ends_the_batch(self):

        def half(root, **_):
            (root / 'sealed.lock').write_text('half a seal\n')
            raise pipeline.PipelineError('the audit could not start')

        self.sealing.side_effect = half
        with self.assertRaisesRegex(
                pipeline.PipelineError,
                'left changes that are not committed.*could not start'):
            self.run_batch(questions=('first',), seal=True)

    def test_a_merged_solution_that_does_not_pass_reaches_the_inbox(self):
        self.sealing.return_value = seal_solutions.SealSolutionsOutcome(
            failed={'toy:first_upper_2': 'the audit found a sorry'})
        outcome = self.run_batch(questions=('first',), seal=True)
        self.assertEqual(outcome.steps[1]['result'], 'sealed 0, 1 did not pass')
        self.assertIn('the audit found a sorry', self.inbox()[0])


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class OrchestratedTest(_Case):
    """A batch whose next question an Orchestrator chooses."""

    def test_the_orchestrator_chooses_the_next_question(self):
        outcome = self.run_batch(decisions=[
            actions.Decision('solve', {'question': 'third'},
                             'its attempts were closest'),
            actions.Decision('stop', {}, 'the others look out of reach'),
        ])
        self.assertEqual(self.worked_on(), ['third'])
        self.assertEqual(outcome.left, ('first', 'second'))
        self.assertEqual(
            [(step['action'], step['by']) for step in outcome.steps],
            [('solve', executor.ORCHESTRATOR), ('stop', executor.ORCHESTRATOR)])
        self.assertEqual(outcome.ended, 'the others look out of reach')
        self.assertTrue(self.solving.call_args.args[2].scheduler.orchestrator)

    def test_a_question_outside_the_batch_is_refused(self):
        outcome = self.run_batch(decisions=[
            actions.Decision('solve', {'question': 'fourth'}, 'it is open'),
            actions.Decision('solve', {'question': 'second'}, 'then this'),
            actions.Decision('stop', {}, 'enough'),
        ])
        self.assertEqual(self.worked_on(), ['second'])
        self.assertEqual(self.asked[1][2],
                         ['"question" takes one of first, second, third'])
        self.assertEqual(outcome.steps[0]['runs'], ['decision-1', 'decision-2'])

    def test_the_runs_of_its_decisions_count_for_the_cap(self):
        self.tokens = {'decision-1': 7, 'run-first': 5}
        outcome = self.run_batch(decisions=[
            actions.Decision('solve', {'question': 'first'}, 'first'),
            actions.Decision('stop', {}, 'enough'),
        ],
                                 cap=1000.0)
        self.assertEqual(self.solving.call_args.args[2].scheduler.budget, 993.0)
        self.assertEqual(outcome.used, 12.0)

    def test_the_digest_says_where_each_question_stands(self):
        self.run_batch(decisions=[
            actions.Decision('solve', {'question': 'first'}, 'first'),
            actions.Decision('stop', {}, 'enough'),
        ],
                       cap=5000.0)
        first, second = self.asked[0][0], self.asked[1][0]
        self.assertIn('Questions: 3 of 3 wait.', first)
        self.assertIn('This is the first step of the batch.', first)
        self.assertIn('`second`: waits.', first)
        self.assertIn('Questions: 2 of 3 wait.', second)
        self.assertIn(
            '`first`: worked on in this batch, 2 attempt(s) on record: '
            'upper 2.', second)
        self.assertIn('Step 1: `solve` {"question": "first"}', second)
        self.assertIn('of a cap of 5k used', second)


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class OneQuestionTest(fake_repo.TestCase):
    """A batch of the toy challenge, through ``auto_solve`` itself."""

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        fake_repo.write_solvable(self.root)
        lock_fixture.publish_runs(self.root)
        fake_repo.init_git(self.root)
        self.lean = solve_test.ProvedTheorems()
        self.lines = []

    def run_batch(self, plans, **options) -> batch.BatchOutcome:
        """Runs the batch with a scripted Solver that follows plans."""
        return batch.auto_batch(
            self.root,
            batch.BatchOptions(
                (solve_test.QUESTION,),
                solving=auto_solve.AutoSolveOptions(
                    scheduler=solve.SolveOptions(rounds=1, planning=False)),
                **options),
            environ=fake_repo.ENVIRON,
            executor=fake_repo.reporting(
                solve_test.agents(solve_test.ScriptedSolver(self.lean, plans),
                                  None)),
            runner_factory=lambda env: self.lean,
            git_runner=fake_repo.git_runner,
            log=self.lines.append)

    def test_what_holds_is_delivered_on_its_branch(self):
        outcome = self.run_batch({
            'lower': [{
                'value': '17/12'
            }],
            'upper': [{
                'value': '2'
            }]
        })
        task = outcome.tasks[solve_test.QUESTION]
        self.assertEqual(task['challenge'], f'toy@{solve_test.QUESTION}')
        self.assertEqual(
            sorted(solution['unit'] for solution in task['solutions']),
            ['toy:worst_ratio_lower_17_over_12', 'toy:worst_ratio_upper_2'])
        for solution in task['solutions']:
            self.assertTrue(
                fake_repo.git(self.root, 'rev-parse', solution['branch']))
        self.assertEqual(fake_repo.git(self.root, 'branch', '--show-current'),
                         'main')
        # Each run of the scripted backend reports 23 weighted tokens.
        self.assertEqual(outcome.used, 46.0)

    def test_a_solution_that_is_not_merged_is_not_sealed(self):
        outcome = self.run_batch({'upper': [{'value': '2'}]}, seal=True)
        self.assertEqual([step['action'] for step in outcome.steps],
                         ['solve', 'seal', 'stop'])
        self.assertEqual(outcome.sealed, ())
        self.assertEqual(outcome.waiting, ('toy:worst_ratio_upper_2',))
        self.assertEqual(outcome.steps[1]['result'],
                         'sealed 0, 1 not merged yet')
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')


if __name__ == '__main__':
    unittest.main()
