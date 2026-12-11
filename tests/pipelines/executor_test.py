"""Tests for loopgt.pipelines.executor: the steps of a task."""

import pathlib
import shutil
import tempfile
import unittest

from loopgt.pipelines import actions
from loopgt.pipelines import executor
from loopgt.pipelines import pipeline

WORK = actions.Action('work', actions.ROUND, 'A round of work.')
LOOK = actions.Action('look', actions.RUN, 'One look.')
NOTE = actions.Action('note', actions.NONE, 'A note, by code alone.')


class Task:
    """A task of ``rounds`` rounds of work, each of which costs 10 tokens.

    Attributes:
        done: The actions carried out, in order.
        steps: The steps kept.
        counted: The runs taken to decide.
    """

    unit = 'toy@task'

    def __init__(self, rounds=2, extra=()):
        self.rounds = rounds
        self.extra = tuple(extra)
        self.done = []
        self.steps = []
        self.counted = []
        self.tokens = 0.0

    def menu(self):
        """The round while one is left, with the extra actions, and stop."""
        offers = []
        if self.done.count('work') < self.rounds:
            offers += [actions.Offer(action) for action in self.extra]
            offers.append(actions.Offer(WORK))
        return [*offers, actions.Offer(actions.STOP)]

    def default(self, menu):
        """A round while one is on the menu."""
        if actions.offered(menu, 'work'):
            return actions.Decision('work', {}, 'a round is left')
        return actions.Decision('stop', {}, 'the rounds are run')

    def perform(self, decision):
        """Notes the action and what it cost."""
        self.done.append(decision.action)
        self.tokens += {'work': 10, 'look': 1}.get(decision.action, 0)
        return f'{decision.action} {self.done.count(decision.action)}'

    def digest(self):
        """How far the task is."""
        return f'{len(self.done)} action(s) done.'

    def keep(self, step):
        """Notes a step."""
        self.steps.append(step)

    def count(self, run_id):
        """Notes a run that decided, at one token."""
        self.counted.append(run_id)
        self.tokens += 1

    def used(self):
        """The tokens used so far."""
        return self.tokens


class Scripted:
    """Plays the Orchestrator: it gives the next of its answers, each a
    decision or None for a run that gave none.

    Attributes:
        asked: What each call got: the digest, the names on the menu, and
            what was wrong before.
    """

    def __init__(self, answers):
        self.answers = list(answers)
        self.asked = []

    def __call__(self, digest, menu, wrong):
        self.asked.append((digest, actions.names(menu), list(wrong)))
        answer = self.answers.pop(0)
        run_id = f'run-{len(self.asked)}'
        if answer is None:
            return run_id, None
        if answer == 'not started':
            return None, None
        return run_id, actions.Decision(*answer)


class ExecutorTest(unittest.TestCase):
    """The executor on a small task."""

    def setUp(self):
        self.root = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.root)
        self.lines = []

    def run_task(self, task, **options):
        """Runs a task at the test's root, with its log kept."""
        return executor.run(task, self.root, log=self.lines.append, **options)

    def test_the_default_policy_runs_a_task_to_its_end(self):
        task = Task()
        ended = self.run_task(task)
        self.assertEqual(task.done, ['work', 'work'])
        self.assertEqual(
            ended, executor.Ended('the rounds are run', executor.DEFAULT, 3))
        self.assertEqual([step['action'] for step in task.steps],
                         ['work', 'work', 'stop'])
        self.assertEqual(
            task.steps[0], {
                'action': 'work',
                'arguments': {},
                'why': 'a round is left',
                'by': executor.DEFAULT,
                'runs': [],
                'result': 'work 1'
            })
        self.assertEqual(task.steps[-1]['result'], 'stopped')
        self.assertIn(
            'toy@task: step 1: work, by the default policy: a round is left',
            self.lines)

    def test_the_switch_stops_before_anything_starts(self):
        executor.pause_file(self.root).parent.mkdir()
        executor.pause_file(self.root).write_text('')
        task = Task()
        ended = self.run_task(task)
        self.assertTrue(ended.paused)
        self.assertEqual((task.done, task.steps, ended.steps), ([], [], 0))
        self.assertIn('runs/PAUSED exists', ended.why)
        # Without the file the task goes on.
        executor.pause_file(self.root).unlink()
        self.assertFalse(self.run_task(task).paused)
        self.assertEqual(task.done, ['work', 'work'])

    def test_a_spent_cap_leaves_nothing_with_a_cost_on_the_menu(self):
        task = Task(rounds=3)
        ended = self.run_task(task, cap=15)
        # The first round spends 10 of 15, the second starts and spends
        # the rest: an action that started runs to its end.
        self.assertEqual(task.done, ['work', 'work'])
        self.assertEqual(ended.by, executor.CAP)
        self.assertIn('the budget of 15 tokens is spent', ended.why)
        self.assertIn('used 20', ended.why)
        self.assertEqual(task.steps[-1]['by'], executor.CAP)
        self.assertIn('toy@task: 10 of a budget of 15 tokens spent', self.lines)

    def test_under_a_spent_cap_the_default_policy_decides_what_is_left(self):
        task = Task(rounds=2, extra=(NOTE,))
        orchestrator = Scripted([('work', {}, 'go'), ('note', {}, 'free')])
        # A decision counts one token, a round ten: the cap is spent after
        # the first round. "note" is still on the menu beside "stop", and
        # no run of the Orchestrator starts above the cap to choose it.
        ended = self.run_task(task, cap=11, orchestrator=orchestrator)
        self.assertEqual(task.done, ['work'])
        self.assertEqual(len(orchestrator.asked), 1)
        self.assertEqual((ended.why, ended.by),
                         ('the rounds are run', executor.DEFAULT))

    def test_a_task_that_ended_anyway_does_not_end_by_the_cap(self):
        task = Task(rounds=1)
        ended = self.run_task(task, cap=10)
        # The one round spends the cap, and nothing was left to start.
        self.assertEqual(task.done, ['work'])
        self.assertEqual((ended.why, ended.by),
                         ('the rounds are run', executor.DEFAULT))

    def test_the_switch_is_read_again_after_a_decision(self):
        task = Task()
        switch = executor.pause_file(self.root)

        def orchestrator(digest, menu, wrong):
            del digest, menu, wrong  # Unused.
            # The switch appears while the run decides.
            switch.parent.mkdir(exist_ok=True)
            switch.write_text('')
            return 'run-1', actions.Decision('work', {}, 'go')

        ended = self.run_task(task, orchestrator=orchestrator)
        self.assertTrue(ended.paused)
        # The decision is not carried out and not kept; its run counts.
        self.assertEqual((task.done, task.steps, ended.steps), ([], [], 0))
        self.assertEqual(task.counted, ['run-1'])

    def test_the_orchestrator_decides_each_step(self):
        task = Task(rounds=3, extra=(LOOK,))
        orchestrator = Scripted([('look', {}, 'first a look'),
                                 ('work', {}, 'then work'),
                                 ('stop', {}, 'one round was enough')])
        ended = self.run_task(task, orchestrator=orchestrator)
        self.assertEqual(task.done, ['look', 'work'])
        self.assertEqual(
            ended,
            executor.Ended('one round was enough', executor.ORCHESTRATOR, 3))
        self.assertEqual([(step['by'], step['runs']) for step in task.steps],
                         [(executor.ORCHESTRATOR, ['run-1']),
                          (executor.ORCHESTRATOR, ['run-2']),
                          (executor.ORCHESTRATOR, ['run-3'])])
        self.assertEqual(task.counted, ['run-1', 'run-2', 'run-3'])
        self.assertEqual(orchestrator.asked[0],
                         ('0 action(s) done.', ['look', 'work', 'stop'], []))

    def test_a_decision_off_the_menu_is_asked_for_once_more(self):
        task = Task(rounds=1)
        orchestrator = Scripted([('deliver', {}, 'ship it'),
                                 ('work', {}, 'a round then'),
                                 ('stop', {}, 'done')])
        self.run_task(task, orchestrator=orchestrator)
        self.assertEqual(task.done, ['work'])
        self.assertEqual(
            orchestrator.asked[1][2],
            ['the action "deliver" is not on the menu (work, stop)'])
        self.assertEqual(task.steps[0]['by'], executor.ORCHESTRATOR)
        # Both runs made the decision of the step.
        self.assertEqual(task.steps[0]['runs'], ['run-1', 'run-2'])
        self.assertTrue(
            any('the decision of run run-1 is not carried out' in line
                for line in self.lines))

    def test_the_default_policy_decides_a_step_that_got_no_decision(self):
        task = Task(rounds=3)
        orchestrator = Scripted([
            None, ('deliver', {}, 'ship it'), ('work', {}, 'now a round'),
            ('stop', {}, 'done')
        ])
        self.run_task(task, orchestrator=orchestrator)
        self.assertEqual(task.done, ['work', 'work'])
        self.assertEqual(
            [step['by'] for step in task.steps],
            [executor.DEFAULT, executor.ORCHESTRATOR, executor.ORCHESTRATOR])
        self.assertEqual(task.steps[0]['why'], 'a round is left')
        self.assertEqual(task.steps[0]['runs'], ['run-1', 'run-2'])
        self.assertEqual(
            orchestrator.asked[1][2],
            ['the run before wrote no decision that could be read'])

    def test_after_steps_in_a_row_without_a_decision_it_is_not_asked(self):
        task = Task(rounds=4)
        orchestrator = Scripted(['not started'] * 4)
        ended = self.run_task(task, orchestrator=orchestrator)
        # Two tries for each of two steps, then the default policy alone.
        self.assertEqual(len(orchestrator.asked),
                         executor.TRIES * executor.GIVE_UP)
        self.assertEqual(task.done, ['work'] * 4)
        self.assertEqual(ended.by, executor.DEFAULT)
        self.assertEqual(task.counted, [])
        self.assertTrue(
            any(
                line.endswith('and the rest of the task')
                for line in self.lines))

    def test_a_menu_that_holds_stop_alone_needs_no_decision(self):
        task = Task(rounds=0)
        orchestrator = Scripted([])
        ended = self.run_task(task, orchestrator=orchestrator)
        self.assertEqual(orchestrator.asked, [])
        self.assertEqual((ended.why, ended.by),
                         ('the rounds are run', executor.DEFAULT))

    def test_a_default_policy_that_leaves_the_menu_is_an_error(self):
        task = Task()
        task.default = lambda menu: actions.Decision('deliver', {}, 'ship')
        with self.assertRaisesRegex(
                pipeline.PipelineError, 'the default policy chose what is '
                'not on the menu'):
            self.run_task(task)
        self.assertEqual(task.done, [])

    def test_a_task_that_does_not_end_is_stopped(self):
        task = Task(rounds=executor.MOST_STEPS + 5)
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'did not end within'):
            self.run_task(task)
        self.assertEqual(len(task.done), executor.MOST_STEPS)


if __name__ == '__main__':
    unittest.main()
