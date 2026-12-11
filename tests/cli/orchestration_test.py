"""Tests for loopgt.cli: the flags of the Orchestrator and the command
``auto-batch``."""

import contextlib
import io
import json
import os
import unittest
from unittest import mock

from loopgt import cli
from loopgt.cli import batch as batch_cli
from loopgt.cli import pipelines as pipelines_cli
from loopgt.pipelines import auto_solve
from loopgt.pipelines import batch
from loopgt.pipelines import paper
from tests import fake_repo


class AutoSolveOrchestratorTest(fake_repo.TestCase):
    """``auto-solve --orchestrator`` and ``--decide-only``."""

    def _main(self, *flags: str, found=None) -> tuple[int, str, str, dict]:
        outcome = auto_solve.AutoSolveOutcome(challenge='toy@worst_ratio',
                                              attempts=2,
                                              crossing='')
        output, errors = io.StringIO(), io.StringIO()
        with mock.patch.dict(os.environ, {
                'LOOPGT_ROOT': str(self.root),
                **fake_repo.ENVIRON
        }), mock.patch.object(auto_solve, 'auto_solve',
                              return_value=outcome) as started, \
                mock.patch.object(auto_solve, 'decide',
                                  return_value=found) as decided, \
                contextlib.redirect_stdout(output), \
                contextlib.redirect_stderr(errors):
            os.environ.pop('LOOPGT_PROFILE', None)
            code = cli.main(['auto-solve', 'worst_ratio', *flags])
        return code, output.getvalue(), errors.getvalue(), {
            'started': started,
            'decided': decided
        }

    def _found(self, **fields) -> dict:
        return {
            'challenge': 'toy@worst_ratio',
            'menu': ['plan', 'solve_round', 'stop'],
            'default': {
                'action': 'solve_round',
                'arguments': {},
                'why': 'round 1 of 2'
            },
            'run_id': 'run-1',
            'orchestrator': {
                'action': 'plan',
                'arguments': {},
                'why': 'two Solvers on one side'
            },
            'problems': [],
            **fields
        }

    def test_the_orchestrator_is_off_unless_asked_for(self):
        _, _, _, calls = self._main('--solvers', '1')
        options = calls['started'].call_args.args[2].scheduler
        self.assertFalse(options.orchestrator)
        calls['decided'].assert_not_called()

    def test_the_flag_and_the_cap_reach_the_scheduler(self):
        _, _, _, calls = self._main('--orchestrator', '--budget', '5000000')
        options = calls['started'].call_args.args[2].scheduler
        self.assertTrue(options.orchestrator)
        self.assertEqual(options.budget, 5000000)

    def test_a_decision_alone_starts_no_solver(self):
        code, output, _, calls = self._main('--decide-only',
                                            found=self._found())
        self.assertEqual(code, 0)
        calls['started'].assert_not_called()
        printed = json.loads(output)
        self.assertEqual(printed['orchestrator']['action'], 'plan')
        self.assertEqual(printed['default']['action'], 'solve_round')

    def test_a_decision_off_the_menu_exits_with_1(self):
        code, _, _, _ = self._main(
            '--decide-only',
            found=self._found(problems=['"merge" is not on the menu']))
        self.assertEqual(code, 1)

    def test_no_decision_exits_with_1(self):
        code, _, _, _ = self._main('--decide-only',
                                   found=self._found(orchestrator=None,
                                                     run_id=None))
        self.assertEqual(code, 1)

    def test_informal_provers_take_no_orchestrator(self):
        for flag in ('--orchestrator', '--decide-only'):
            with self.subTest(flag=flag):
                code, output, _, calls = self._main('--informal', '--side',
                                                    'upper', flag)
                self.assertEqual(code, 2)
                self.assertIn('not with --informal', output)
                calls['started'].assert_not_called()
                calls['decided'].assert_not_called()

    def test_the_estimate_says_that_it_is_the_default_policys(self):
        with mock.patch.object(pipelines_cli.estimate,
                               'of_auto_solve',
                               return_value='the table'):
            code, output, _, calls = self._main('--estimate', '--orchestrator')
            _, plain, _, _ = self._main('--estimate')
        self.assertEqual(code, 0)
        self.assertIn('the table', output)
        self.assertIn('What bounds the command is --budget', output)
        self.assertNotIn('--budget', plain)
        calls['started'].assert_not_called()


class AutoBatchTest(fake_repo.TestCase):
    """``auto-batch`` passes the batch on and reports."""

    def _main(self, *flags: str, **fields) -> tuple[int, str, str, mock.Mock]:
        outcome = batch.BatchOutcome(
            **{
                'name': 'batch-1',
                'tasks': {
                    'first': {},
                    'second': {}
                },
                'left': (),
                'sealed': (),
                'waiting': ('toy:first_upper_2',),
                'steps': (),
                'used': 1200000.0,
                'ended': 'every question of the batch was worked on',
                **fields
            })
        output, errors = io.StringIO(), io.StringIO()
        with mock.patch.dict(os.environ, {
                'LOOPGT_ROOT': str(self.root),
                **fake_repo.ENVIRON
        }), mock.patch.object(batch, 'auto_batch',
                              return_value=outcome) as started, \
                contextlib.redirect_stdout(output), \
                contextlib.redirect_stderr(errors):
            os.environ.pop('LOOPGT_PROFILE', None)
            code = cli.main(['auto-batch', 'first', 'second', *flags])
        return code, output.getvalue(), errors.getvalue(), started

    def test_the_command_line_is_the_batch(self):
        code, output, errors, started = self._main('--budget', '40M', '--merge',
                                                   'wait', '--deliver', 'pr',
                                                   '--seal', '--solvers', '3',
                                                   '--rounds', '1',
                                                   '--orchestrator', '--name',
                                                   'tonight')
        self.assertEqual(code, 0)
        options = started.call_args.args[1]
        self.assertEqual(options.questions, ('first', 'second'))
        self.assertEqual(options.cap, 40000000)
        self.assertTrue(options.orchestrator)
        self.assertTrue(options.seal)
        self.assertEqual(options.name, 'tonight')
        self.assertEqual(options.solving.merge, 'wait')
        self.assertEqual(options.solving.deliver, 'pr')
        self.assertEqual(options.solving.scheduler.solvers, 3)
        self.assertEqual(options.solving.scheduler.rounds, 1)
        self.assertEqual(json.loads(output)['name'], 'batch-1')
        self.assertIn(
            'BATCH batch-1: 2 of 2 question(s) worked on, 1.2M weighted '
            'tokens used; 0 solution(s) sealed; 1 delivered and not sealed.',
            errors)

    def test_by_default_nothing_seals_and_nothing_waits(self):
        _, _, _, started = self._main()
        options = started.call_args.args[1]
        self.assertFalse(options.seal)
        self.assertFalse(options.orchestrator)
        self.assertIsNone(options.cap)
        self.assertEqual(options.solving.merge, 'auto')
        self.assertEqual(options.name, '')

    def test_questions_left_exit_with_1(self):
        code, _, _, _ = self._main(left=('second',))
        self.assertEqual(code, 1)

    def test_a_paused_batch_says_how_to_go_on(self):
        code, _, errors, _ = self._main(paused=True)
        self.assertEqual(code, 1)
        self.assertIn('PAUSED: remove runs/PAUSED', errors)

    def test_an_orchestrated_batch_needs_a_cap(self):
        code, output, _, started = self._main('--orchestrator')
        self.assertEqual(code, 2)
        self.assertIn('needs a cap', output)
        started.assert_not_called()

    def test_the_estimate_starts_nothing(self):
        with mock.patch.object(batch_cli.estimate,
                               'of_auto_solve',
                               side_effect=lambda root, question, *_, **__:
                               f'the table of {question}') as priced:
            code, output, _, started = self._main('--estimate')
        self.assertEqual(code, 0)
        self.assertEqual(priced.call_count, 2)
        self.assertIn('the table of second', output)
        self.assertIn('under one cap', output)
        started.assert_not_called()


class AutoPaperOrchestratorTest(fake_repo.TestCase):
    """``auto-paper --orchestrator`` reaches the paper's options."""

    def _options(self, *flags: str) -> paper.PaperOptions:
        with mock.patch.dict(os.environ, {
                'LOOPGT_ROOT': str(self.root),
                **fake_repo.ENVIRON
        }), mock.patch.object(paper, 'auto_paper',
                              return_value=paper.PaperOutcome(
                                  branch='paper/toy-1',
                                  complete=True,
                                  stopped='',
                                  voided=False,
                                  merged=(),
                                  report='A report.')) as started, \
                contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(io.StringIO()):
            os.environ.pop('LOOPGT_PROFILE', None)
            cli.main(['auto-paper', 'toy', '--source', 'paper.pdf', *flags])
        return started.call_args.args[2]

    def test_it_is_off_unless_asked_for(self):
        self.assertFalse(self._options('--auto-solve').orchestrator)

    def test_the_flag_reaches_the_options(self):
        self.assertTrue(
            self._options('--auto-solve', '--orchestrator').orchestrator)


if __name__ == '__main__':
    unittest.main()
