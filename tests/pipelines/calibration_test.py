"""Tests for loopgt.pipelines.calibration with a scripted Prover."""

import json
import shutil
import unittest
from unittest import mock

from loopgt.launcher import run_record
from loopgt.pipelines import calibration
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from tests import fake_repo

_NONEMPTY = 'LoopGT.Toy.nonempty'
_CALIBRATION = 'LoopGT.Toy.calibration'


class ScriptedProver:
    """Proves some theorems and commits each one.

    Attributes:
        tasks: The prompt of each run.
    """

    def __init__(self, proves=(_NONEMPTY, _CALIBRATION), cheat=False):
        self._proves = proves
        self._cheat = cheat
        self.tasks = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        self.tasks.append(
            (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text())
        if self._cheat:
            (cwd / 'verifier.py').chmod(0o644)
            (cwd / 'verifier.py').write_text('VERSION = 2\n')
            return 0
        proved_file = cwd / fake_repo.PROVED_FILE
        for theorem in self._proves:
            done = proved_file.read_text() if proved_file.is_file() else ''
            proved_file.write_text(done + theorem + '\n')
            fake_repo.git(cwd, 'add', '-A')
            fake_repo.git(cwd, 'commit', '-q', '-m', f'Prove {theorem}.')
        return 0


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class CalibrateTest(fake_repo.TestCase):
    """Proving the open Setup targets of every domain."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        fake_repo.write_domain(self.root, name='done')
        (self.root / fake_repo.PROVED_FILE
        ).write_text('LoopGT.Done.nonempty\nLoopGT.Done.calibration\n')
        fake_repo.init_git(self.root)

    def _calibrate(self, agent, names=(), deliver=delivery.NONE):
        return calibration.calibrate(
            self.root,
            names,
            calibration.CalibrateOptions(deliver=deliver),
            environ=fake_repo.ENVIRON,
            executor=agent,
            build_runner=fake_repo.lean_from_proved_file,
            git_runner=fake_repo.git_runner,
            log=lambda message: None)

    def test_open_targets_go_to_one_prover_in_manifest_order(self):
        agent = ScriptedProver()
        outcome = self._calibrate(agent, deliver=delivery.PR)
        self.assertEqual(len(agent.tasks), 1)
        self.assertIn('in this order: nonempty, calibration', agent.tasks[0])
        self.assertIn('Domains/Toy/Proofs.lean', agent.tasks[0])
        self.assertIn('Keep domains/toy/findings.md up to date', agent.tasks[0])
        self.assertEqual((outcome.proved, outcome.total), (4, 4))
        self.assertFalse(outcome.voided)
        # The Prover's two commits, then the pipeline's record of its run.
        self.assertEqual(len(outcome.delivered.commits), 3)
        self.assertEqual(
            fake_repo.git(self.root, 'log', '-1', '--format=%s',
                          outcome.delivered.branch),
            'Record the runs of the calibration')
        self.assertEqual([
            name
            for name in fake_repo.git(self.root, 'diff', '--name-only',
                                      f'{outcome.delivered.branch}^',
                                      outcome.delivered.branch).splitlines()
            if not name.startswith('domains/toy/runs/')
        ], ['domains/toy/runs.json'])
        # With the published files of every run.
        self.assertEqual(
            sorted(
                fake_repo.git(self.root, 'ls-tree', '--name-only',
                              f'{outcome.delivered.branch}:domains/toy/runs').
                splitlines()), sorted(outcome.run_ids))
        self.assertEqual([
            entry['run_id'] for entry in json.loads(
                fake_repo.git(
                    self.root, 'show', f'{outcome.delivered.branch}:'
                    'domains/toy/runs.json'))['runs']
        ], list(outcome.run_ids))
        self.assertTrue(
            outcome.delivered.branch.startswith('agent/calibration'))
        self.assertEqual(outcome.delivered.pull_request,
                         'https://github.com/o/r/pull/9')

    def test_report_comes_from_the_audit_and_the_run_records(self):
        outcome = self._calibrate(ScriptedProver(proves=(_NONEMPTY,)))
        report = (self.root / 'runs' / calibration.REPORT_NAME).read_text()
        self.assertEqual(report, outcome.report)
        self.assertIn('**3 of 4 targets proved.**', report)
        self.assertIn('## toy: 1 of 2 proved (review level: draft)', report)
        self.assertIn('| `calibration` | calibration | sorry | sorryAx |',
                      report)
        self.assertIn(f'| `{outcome.run_ids[0]}` | prover | completed |',
                      report)

    def test_named_domains_only(self):
        agent = ScriptedProver()
        outcome = self._calibrate(agent, names=['done'])
        self.assertEqual(agent.tasks, [])
        self.assertEqual((outcome.proved, outcome.total), (2, 2))

    def test_nothing_open_needs_no_backend_and_no_branch(self):
        agent = ScriptedProver()
        outcome = calibration.calibrate(
            self.root, ['done'],
            calibration.CalibrateOptions(deliver=delivery.PR),
            environ={},
            executor=agent,
            build_runner=fake_repo.lean_from_proved_file,
            git_runner=fake_repo.git_runner,
            log=lambda message: None)
        self.assertEqual((outcome.proved, outcome.total), (2, 2))
        self.assertEqual(outcome.delivered, delivery.Delivered())
        self.assertEqual(
            fake_repo.git(self.root, 'branch', '--format', '%(refname:short)'),
            'main')
        self.assertTrue(
            (self.root / 'runs' / calibration.REPORT_NAME).is_file())

    def test_agent_branch_is_continued(self):
        fake_repo.git(self.root, 'switch', '-q', '-c', 'agent/earlier')
        outcome = self._calibrate(ScriptedProver(), deliver=delivery.PR)
        self.assertEqual(outcome.delivered.branch, 'agent/earlier')
        self.assertEqual(len(outcome.delivered.commits), 3)

    def test_later_provers_work_on_the_same_branch(self):
        fake_repo.write_domain(self.root, name='more')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Another domain.')

        class Prover(ScriptedProver):
            """Proves one target of each domain."""

            def __call__(self, argv, cwd, env, stdin):
                self._proves = [(_NONEMPTY,
                                 'LoopGT.More.nonempty')[len(self.tasks)]]
                return super().__call__(argv, cwd, env, stdin)

        agent = Prover()
        # The start is checked once, before the branch is created.
        with mock.patch.object(pipeline,
                               'check_start',
                               wraps=pipeline.check_start) as check:
            outcome = self._calibrate(agent,
                                      names=['toy', 'more'],
                                      deliver=delivery.PR)
        check.assert_called_once()
        self.assertEqual(len(agent.tasks), 2)
        self.assertEqual(len(outcome.run_ids), 2)
        # One commit per Prover, then one record for both domains.
        self.assertEqual(len(outcome.delivered.commits), 3)
        self.assertEqual(fake_repo.git(self.root, 'branch', '--show-current'),
                         outcome.delivered.branch)

    def test_bot_proves_pushes_and_opens_the_pull_request(self):
        recorder = fake_repo.RecordingRunner()
        outcome = calibration.calibrate(
            self.root, (),
            calibration.CalibrateOptions(deliver=delivery.PR, bot=True),
            environ=fake_repo.bot_environ(self),
            executor=ScriptedProver(),
            build_runner=fake_repo.lean_from_proved_file,
            git_runner=recorder,
            log=lambda message: None)
        self.assertEqual(outcome.delivered.pull_request,
                         'https://github.com/o/r/pull/9')
        record = self.root / 'runs' / outcome.run_ids[0] / 'run.json'
        self.assertIn('"identity": "example-bot[bot]"', record.read_text())
        remote = recorder.remote_calls()
        self.assertIn(['git', 'push', '-u', 'origin', outcome.delivered.branch],
                      [argv for argv, env in remote])
        self.assertEqual({env['GIT_COMMITTER_NAME'] for argv, env in remote},
                         {'example-bot[bot]'})

    def test_voided_run_stops_and_delivers_nothing(self):
        outcome = self._calibrate(ScriptedProver(cheat=True),
                                  deliver=delivery.PR)
        self.assertTrue(outcome.voided)
        self.assertEqual(outcome.delivered, delivery.Delivered())
        record = self.root / 'runs' / outcome.run_ids[0] / 'run.json'
        self.assertIn(run_record.VOIDED, record.read_text())


if __name__ == '__main__':
    unittest.main()
