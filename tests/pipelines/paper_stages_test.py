"""Tests for loopgt.pipelines.paper_stages: the stages of a paper as a task
of the executor. The paper is a stand-in; ``paper_test`` runs real ones."""

import pathlib
import shutil
import tempfile
import unittest

from loopgt.pipelines import actions
from loopgt.pipelines import executor
from loopgt.pipelines import paper_record
from loopgt.pipelines import paper_stages


class Paper:
    """A paper that notes what happens to it."""

    domain = 'toy'

    def __init__(self):
        self.happened = []

    def check_budget(self):
        """Notes a look at the budget."""
        self.happened.append('budget')

    def stage(self, name, stop=None, then=None):
        """Returns a stage that notes its name, runs ``then`` and raises
        ``stop``, if they are given."""

        def run(paper):
            paper.happened.append(name)
            if then is not None:
                then()
            if stop is not None:
                raise stop

        return name, run


class StagesTest(unittest.TestCase):
    """The stages of a paper, carried out by the executor."""

    def setUp(self):
        self.root = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.root)
        self.paper = Paper()
        self.lines = []

    def run_stages(self, *stages):
        """Runs the stages; returns the task and how it ended."""
        task = paper_stages.Stages(self.paper, list(stages))
        return task, executor.run(task, self.root, log=self.lines.append)

    def test_the_stages_run_in_their_order_each_after_a_budget_check(self):
        task, ended = self.run_stages(self.paper.stage('setup'),
                                      self.paper.stage('calibrate'))
        self.assertEqual(self.paper.happened,
                         ['budget', 'setup', 'budget', 'calibrate'])
        self.assertEqual([step['action'] for step in task.steps],
                         ['setup', 'calibrate', 'stop'])
        self.assertEqual(ended.by, executor.DEFAULT)
        self.assertFalse(ended.paused)
        self.assertEqual(ended.why, 'the stages that the command names ended')

    def test_the_menu_holds_the_next_stage_and_the_stop(self):
        task = paper_stages.Stages(self.paper, [self.paper.stage('setup')])
        self.assertEqual(actions.names(task.menu()), ['setup', 'stop'])
        task.done = 1
        self.assertEqual(actions.names(task.menu()), ['stop'])

    def test_the_literature_of_a_statement_has_no_budget_check(self):
        self.run_stages(self.paper.stage(paper_stages.LITERATURE),
                        self.paper.stage('setup'))
        self.assertEqual(self.paper.happened, ['literature', 'budget', 'setup'])

    def test_the_switch_stops_a_paper_between_two_stages(self):
        pause = executor.pause_file(self.root)

        def switch():
            pause.parent.mkdir(parents=True, exist_ok=True)
            pause.write_text('')

        task, ended = self.run_stages(self.paper.stage('setup', then=switch),
                                      self.paper.stage('calibrate'))
        self.assertTrue(ended.paused)
        self.assertEqual(self.paper.happened, ['budget', 'setup'])
        self.assertEqual(task.done, 1)
        self.assertIn('runs/PAUSED exists', ended.why)

    def test_what_stops_a_stage_stops_the_task(self):
        with self.assertRaisesRegex(paper_record.Stop, 'not sealed yet'):
            self.run_stages(
                self.paper.stage('setup',
                                 stop=paper_record.Stop('not sealed yet')),
                self.paper.stage('calibrate'))
        self.assertEqual(self.paper.happened, ['budget', 'setup'])

    def test_no_run_decides_a_stage(self):
        task, _ = self.run_stages(self.paper.stage('setup'))
        self.assertEqual(task.used(), 0.0)
        self.assertTrue(all(step['runs'] == [] for step in task.steps))
        self.assertIn('1 of 1 ended', task.digest())


if __name__ == '__main__':
    unittest.main()
