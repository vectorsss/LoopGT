"""The pipelines write the records of runs of the units they work on."""

import json

from loopgt.pipelines import setup
from loopgt.records import unit_runs
from ci.gate import run_records
from tests import fake_repo
from tests import fake_research
from tests.pipelines import pipeline_test

_RUNS = f'{fake_research.RESULT}/runs.json'


class ResearchRoundTest(fake_research.TestCase):
    """A round's review commit holds the round's runs."""

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        fake_repo.git(self.root, 'commit', '-qam', 'Report.')

    def _entries(self):
        return unit_runs.parse((self.root / _RUNS).read_text())

    def test_each_round_adds_its_runs_and_the_gate_accepts_them(self):
        agent = fake_research.ScriptedResearcher(
            reviews=[('REVISE', 'SUBSTANTIVE'), ('APPROVE', 'INCREMENTAL')])
        first = self.research_one(fake_repo.reporting(agent))
        self.assertEqual(first.problems, ())
        second = self.research_one(fake_repo.reporting(agent))
        self.assertEqual(second.problems, ())
        entries = self._entries()
        self.assertEqual([(entry['run_id'], entry['role'], entry['round'])
                          for entry in entries
                          if entry['role'] != 'explorer'],
                         [(first.run_id, 'researcher', 1),
                          (first.review_run, 'reviewer', 1),
                          (second.run_id, 'researcher', 2),
                          (second.review_run, 'reviewer', 2)])
        # The refuter runs before each Reviewer.
        self.assertEqual([(entry['role'], entry['round']) for entry in entries],
                         [('researcher', 1), ('explorer', 1), ('reviewer', 1),
                          ('researcher', 2), ('explorer', 2), ('reviewer', 2)])
        for entry in entries:
            self.assertEqual(
                (entry['backend'], entry['backend_version'], entry['model'],
                 entry['model_source'], entry['effort'], entry['outcome']),
                ('fake', '2.1.332', 'claude-fable-5-2', 'recorded', 'high',
                 'completed'))
            self.assertEqual(entry['tokens'], {
                'input_tokens': 3,
                'output_tokens': 4
            })
            self.assertEqual(entry['user_config_not_kept_out'], [])
        # Each record is in its round's review commit, which the strict
        # rules require, and the gate finds nothing to object to.
        self.assertIn(
            _RUNS,
            fake_repo.git(self.root, 'show', '--name-only', '--format=',
                          'HEAD').splitlines())
        report = run_records.check(self.root, 'main', 'HEAD', strict=True)
        self.assertEqual(report.problems, [])

    def test_a_resumed_round_records_the_interrupted_run(self):
        first = self.research_one(
            fake_repo.reporting(fake_research.InterruptedResearcher()))
        self.assertIsNotNone(first.interrupted)
        outcome = self.research_one(
            fake_repo.reporting(fake_research.ScriptedResearcher('APPROVE')))
        self.assertEqual([(entry['run_id'], entry['round'])
                          for entry in self._entries()
                          if entry['role'] != 'explorer'],
                         [(first.run_id, 1), (outcome.run_id, 1),
                          (outcome.review_run, 1)])
        self.assertEqual(
            run_records.check(self.root, 'main', 'HEAD', strict=True).problems,
            [])

    def test_nested_runs_go_with_the_research(self):

        def start_an_explorer(root):
            research_run = json.loads(
                (root / fake_research.RESULT /
                 'result.json').read_text())['research_run']
            child = '20261127T235959Z-explorer-fake-0001'
            (root / 'runs' / child).mkdir(parents=True)
            (root / 'runs' / child / 'run.json').write_text(
                json.dumps({
                    'run_id': child,
                    'status': 'completed',
                    'role': 'explorer',
                    'backend': 'fake',
                    'model': 'm1',
                    'parent_run': research_run,
                    'reported_model': 'm1',
                    'backend_version': '1.0',
                    'effort': 'low',
                    'user_config_loaded': [],
                }))

        agent = fake_research.ScriptedResearcher(
            'APPROVE', during_research=start_an_explorer)
        outcome = self.research_one(fake_repo.reporting(agent))
        # The Researcher's Explorer, then the refuter and the Reviewer.
        self.assertEqual([entry['role'] for entry in self._entries()],
                         ['researcher', 'explorer', 'explorer', 'reviewer'])
        self.assertEqual(self._entries()[1]['model'], 'm1')
        self.assertEqual(self._entries()[3]['run_id'], outcome.review_run)


class AutoSetupTest(fake_repo.TestCase):
    """auto-setup adds every run to the pack's record, round by round."""

    def test_runs_are_recorded_with_their_round(self):
        agents = pipeline_test.ScriptedAgents(['REVISE', 'APPROVE'])
        outcome = setup.auto_setup(self.root,
                                   'toy',
                                   'papers/toy.pdf',
                                   setup.SetupOptions(max_rounds=3),
                                   environ=fake_repo.ENVIRON,
                                   executor=agents,
                                   build_runner=fake_repo.lean_from_proved_file,
                                   git_runner=fake_repo.git_runner,
                                   log=lambda message: None)
        self.assertTrue(outcome.sealed)
        entries = unit_runs.load(self.root / 'domains' / 'toy' / 'runs.json')
        self.assertEqual([entry['run_id'] for entry in entries],
                         list(outcome.run_ids))
        self.assertEqual([(entry['role'], entry['round']) for entry in entries],
                         [('modeler', 1), ('setup_reviewer', 1), ('modeler', 2),
                          ('setup_reviewer', 2)])
        self.assertEqual(unit_runs.problems(entries), [])
