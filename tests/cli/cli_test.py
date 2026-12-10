"""Tests for loopgt.cli: how flags and environment combine. The commands on
seals are in ``seal_commands_test``."""

import contextlib
import io
import json
import os
import unittest
from unittest import mock

from loopgt import cli
from loopgt.cli import pipelines as pipelines_cli
from loopgt.core import lean_audit
from loopgt.pipelines import auto_informal
from loopgt.pipelines import auto_solve
from loopgt.pipelines import blind_review
from loopgt.pipelines import challenge
from loopgt.pipelines import interruption
from loopgt.pipelines import limit_wait
from loopgt.pipelines import paper
from loopgt.pipelines import research
from loopgt.pipelines import research_outcome
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import revision
from loopgt.pipelines import scout
from loopgt.pipelines import survey
from tests import fake_repo
from tests.records import unit_runs_test

# Variables of an enclosing run that would change what ``run`` does.
_INHERITED = ('LOOPGT_PERMISSION', 'LOOPGT_HEADLESS', 'LOOPGT_BOT',
              'LOOPGT_RUN_DIR')


class RunPermissionTest(fake_repo.TestCase):
    """The permission level of ``run`` with and without ``--headless``."""

    def _main(self, *argv: str, **environ: str) -> tuple[int, str]:
        output = io.StringIO()
        with mock.patch.dict(os.environ, {
                'LOOPGT_ROOT': str(self.root),
                **fake_repo.ENVIRON,
                **environ
        }):
            for name in _INHERITED:
                if name not in environ:
                    os.environ.pop(name, None)
            with contextlib.redirect_stdout(output):
                code = cli.main(list(argv))
        return code, output.getvalue()

    def _dry_run_argv(self, *flags: str) -> list[str]:
        code, output = self._main('run', '--role', 'prover', '--dry-run',
                                  *flags)
        self.assertEqual(code, 0, output)
        return json.loads(output.split('\n---', 1)[0])['argv']

    def test_headless_run_defaults_to_auto(self):
        self.assertIn('--auto', self._dry_run_argv('--headless'))

    def test_interactive_run_defaults_to_guarded(self):
        self.assertIn('--guarded', self._dry_run_argv())

    def test_inherited_headless_defaults_to_auto(self):
        code, output = self._main('run',
                                  '--role',
                                  'prover',
                                  '--dry-run',
                                  LOOPGT_HEADLESS='1')
        self.assertEqual(code, 0, output)
        self.assertIn('--auto', output)

    def test_headless_guarded_is_refused_up_front(self):
        code, output = self._main('run', '--role', 'prover', '--headless',
                                  '--permission', 'guarded', '--task', 'x')
        self.assertEqual(code, 2)
        self.assertIn('nobody answers', output)
        self.assertFalse((self.root / 'runs').exists())

    def test_a_review_kind_names_a_unit(self):
        code, output = self._main('run', '--role', 'setup_reviewer',
                                  '--review-kind', 'calibration', '--task', 'x')
        self.assertEqual(code, 2)
        self.assertIn('pass --unit', output)
        self.assertFalse((self.root / 'runs').exists())

    def test_headless_guarded_from_the_environment_is_refused(self):
        code, output = self._main('run',
                                  '--role',
                                  'prover',
                                  '--headless',
                                  '--dry-run',
                                  LOOPGT_PERMISSION='guarded')
        self.assertEqual(code, 2)
        self.assertIn('--permission auto', output)


class WaitOnLimitTest(fake_repo.TestCase):
    """``--wait-on-limit`` on the unattended commands that start agents."""

    _COMMANDS = (('auto-paper', 'toy'), ('auto-setup', 'toy', '--source',
                                         'a paper'), ('auto-challenge', 'toy',
                                                      'worst_ratio'),
                 ('auto-research', 'toy'), ('calibrate',))

    def _hours(self, argv):
        """Returns the hours that the command hands to ``limit_wait``."""
        seen = []

        def run(attempt, root, hours):
            del attempt  # Unused: the command itself is not run.
            seen.append((root, hours))
            return 0

        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}), \
                mock.patch.object(limit_wait, 'run', side_effect=run), \
                contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(cli.main(list(argv)), 0)
        self.assertEqual(len(seen), 1)
        root, hours = seen[0]
        self.assertEqual(root.resolve(), self.root.resolve())
        return hours

    def test_every_command_takes_the_flag(self):
        for command in self._COMMANDS:
            with self.subTest(command=command[0]):
                self.assertIsNone(self._hours(command))
                self.assertEqual(self._hours((*command, '--wait-on-limit')),
                                 limit_wait.DEFAULT_HOURS)
                self.assertEqual(
                    self._hours((*command, '--wait-on-limit', '3.5')), 3.5)


class AutoResearchReportTest(fake_repo.TestCase):
    """What ``auto-research`` reports for a round that did not end."""

    def _main(self,
              outcome: research_outcome.ResearchOutcome) -> tuple[int, str]:
        errors = io.StringIO()
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}), \
                mock.patch.object(research, 'auto_research',
                                  return_value=(outcome,)), \
                contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(errors):
            code = cli.main(['auto-research', 'toy'])
        return code, errors.getvalue()

    def test_interrupted_round_is_reported_with_how_to_continue(self):
        left = interruption.Interruption(runs=('r1',),
                                         status='completed',
                                         exit_code=0,
                                         branch='agent/x',
                                         head='c1',
                                         changes=('results/c/claim.md',),
                                         checkpoints=(),
                                         task='Develop a claim.')
        code, errors = self._main(
            research_outcome.ResearchOutcome(
                run_id='r1',
                branch='agent/x',
                commits=(),
                verdicts={},
                grades={},
                statuses={},
                problems=(),
                next_steps=('Continue with this.',),
                interrupted=left))
        self.assertEqual(code, 4)
        self.assertIn('INTERRUPTED, not failed: Continue with this.', errors)

    def test_round_without_a_review_is_reported_with_how_to_continue(self):
        code, errors = self._main(
            research_outcome.ResearchOutcome(run_id='r1',
                                             branch='agent/x',
                                             commits=('c1',),
                                             verdicts={'c': None},
                                             grades={'c': None},
                                             statuses={'c': 'candidate'},
                                             problems=(),
                                             next_steps=('Run the review.',),
                                             waiting='c'))
        self.assertEqual(code, 4)
        self.assertEqual(errors, 'NOT REVIEWED: Run the review.\n')

    def test_round_with_no_claim_is_reported_with_its_notes(self):
        outcome = research_outcome.ResearchOutcome(
            run_id='r1',
            branch='agent/x',
            commits=(),
            verdicts={},
            grades={},
            statuses={},
            problems=(),
            next_steps=(),
            no_claim='notes/no_claim_r1.md')
        code, errors = self._main(outcome)
        self.assertEqual(code, 0)
        self.assertEqual(
            errors, 'NO CLAIM: run r1 ended its round without a claim; the '
            'reasons are in notes/no_claim_r1.md (not written)\n')
        (self.root / 'notes').mkdir()
        (self.root / 'notes' / 'no_claim_r1.md').write_text('Known.\n')
        code, errors = self._main(outcome)
        self.assertEqual(code, 0)
        self.assertTrue(errors.endswith('are in notes/no_claim_r1.md\n'),
                        errors)


class ReviseTest(fake_repo.TestCase):
    """``auto-research --revise`` asks for a revision by a review file."""

    def setUp(self):
        super().setUp()
        outcome = research_outcome.ResearchOutcome(run_id='r1',
                                                   branch='agent/x',
                                                   commits=(),
                                                   verdicts={},
                                                   grades={},
                                                   statuses={},
                                                   problems=(),
                                                   next_steps=())
        patcher = mock.patch.object(research,
                                    'auto_research',
                                    return_value=(outcome,))
        self.addCleanup(patcher.stop)
        self.rounds = patcher.start()

    def _main(self, *flags: str) -> tuple[int, str]:
        output = io.StringIO()
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}), \
                contextlib.redirect_stdout(output), \
                contextlib.redirect_stderr(io.StringIO()):
            code = cli.main(['auto-research', 'toy', *flags])
        return code, output.getvalue()

    def test_review_is_read_and_passed_on(self):
        path = self.root / 'review.md'
        path.write_text('## Required changes\n\n1.  [proof] Close it.\n')
        code, _ = self._main('--revise', 'better_bound', str(path))
        self.assertEqual(code, 0)
        self.rounds.assert_called_once_with(
            self.root.resolve(), 'toy',
            research_outcome.ResearchOptions(revise=revision.Revision(
                'better_bound', 'review.md', '1.  [proof] Close it.')))

    def test_unusable_review_is_an_error(self):
        code, output = self._main('--revise', 'better_bound', 'no/review.md')
        self.assertEqual(code, 2)
        self.assertIn('error: no/review.md is outside the repository', output)
        self.rounds.assert_not_called()

    def test_it_excludes_the_other_kinds_of_first_round(self):
        for flags in (['--survey'], ['--re-review', 'better_bound']):
            with self.assertRaises(SystemExit):
                self._main('--revise', 'better_bound', 'review.md', *flags)
        self.rounds.assert_not_called()


class ChallengeCommandsTest(fake_repo.TestCase):
    """``new-challenge``, ``levels`` and ``auto-challenge``."""

    def _main(self, *argv: str) -> tuple[int, str]:
        output = io.StringIO()
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}), \
                contextlib.redirect_stdout(output):
            code = cli.main(list(argv))
        return code, output.getvalue()

    def test_new_challenge_and_levels(self):
        fake_repo.write_domain(self.root)
        fake_repo.write_question(self.root)
        code, output = self._main('new-challenge', 'toy', 'worst_ratio',
                                  '--kind', 'conjecture')
        self.assertEqual(code, 0)
        self.assertIn('wrote domains/toy/challenges/worst_ratio.json', output)
        code, output = self._main('levels')
        self.assertEqual(code, 0)
        self.assertEqual(output.splitlines(),
                         ['toy\tdraft', 'toy@worst_ratio\tdraft'])

    def test_auto_challenge_passes_its_options_on(self):
        outcome = challenge.ChallengeOutcome(sealed=True,
                                             rounds=1,
                                             run_ids=('r1', 'r2'))
        with mock.patch.object(challenge,
                               'auto_challenge',
                               return_value=outcome) as auto:
            code, output = self._main('auto-challenge', 'toy', 'worst_ratio',
                                      '--kind', 'conjecture', '--max-rounds',
                                      '2', '--deliver', 'pr')
        self.assertEqual(code, 0)
        self.assertTrue(json.loads(output)['sealed'])
        auto.assert_called_once_with(self.root.resolve(),
                                     'toy',
                                     'worst_ratio',
                                     challenge.ChallengeOptions(
                                         max_rounds=2,
                                         kind='conjecture',
                                         permission=None,
                                         deliver='pr'),
                                     session=mock.ANY)


class SolutionCommandsTest(fake_repo.TestCase):
    """``new-solution`` and ``seal-solutions``."""

    def _main(self, *argv: str) -> tuple[int, str]:
        output = io.StringIO()
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}), \
                contextlib.redirect_stdout(output):
            code = cli.main(list(argv))
        return code, output.getvalue()

    def test_new_solution_of_each_kind(self):
        fake_repo.write_solvable(self.root)
        code, output = self._main('new-solution', 'worst_ratio', '--side',
                                  'upper', '--value', '7/4', '--agent', 'a',
                                  '--model', 'm')
        self.assertEqual(code, 0)
        self.assertIn('wrote results/worst_ratio_upper_7_over_4/result.json',
                      output)
        with self.assertRaises(SystemExit):
            self._main('new-solution', 'worst_ratio', '--proves', '--side',
                       'lower')
        code, output = self._main('new-solution', 'worst_ratio', '--side',
                                  'lower', '--value', '2', '--assuming',
                                  'big_conjecture')
        self.assertEqual(code, 0)
        self.assertIn('wrote domains/toy/challenges/big_conjecture.json',
                      output)

    def test_record_runs_says_how_a_solutions_record_is_committed(self):
        fake_repo.write_solvable(self.root)
        self._main('new-solution', 'worst_ratio', '--side', 'upper', '--value',
                   '7/4', '--agent', 'a', '--model', 'm')
        run_id = '20261205T100000Z-solver-claude-code-1a2b'
        folder = self.root / 'runs' / run_id
        folder.mkdir(parents=True)
        (folder / 'run.json').write_text(
            json.dumps(unit_runs_test.run_record(run_id)))
        with mock.patch.dict(os.environ):
            os.environ.pop('LOOPGT_RUN_DIR', None)
            code, output = self._main('record-runs',
                                      'toy:worst_ratio_upper_7_over_4', run_id)
        self.assertEqual(code, 0, output)
        self.assertIn(
            'added 1 run(s) to results/worst_ratio_upper_7_over_4/runs.json',
            output)
        self.assertIn('under the owner\'s rules, or in a manual stage', output)
        self.assertNotIn('review commit', output)

    def test_new_informal_says_what_to_write(self):
        fake_repo.write_solvable(self.root)
        name = 'worst_ratio_upper_7_over_4_informal'
        arguments = ('new-informal', 'worst_ratio', '--side', 'upper',
                     '--value', '7/4')
        code, output = self._main(*arguments)
        self.assertEqual(code, 0)
        self.assertIn(f'wrote results/{name}/result.json', output)
        self.assertIn(f'Next: write the proof in results/{name}/proof.md',
                      output)
        self.assertIn('List what the result cites in sources.json beside it',
                      output)
        self.assertNotIn('cannot hold together', output)
        # Written twice, or with nothing new to say: refused.
        code, output = self._main(*arguments)
        self.assertEqual(code, 2)
        self.assertIn(f'the informal result "{name}" already exists', output)
        with self.assertRaises(SystemExit):
            self._main('new-informal', 'worst_ratio', '--proves', '--side',
                       'lower')
        code, output = self._main('new-informal', 'worst_ratio', '--proves')
        self.assertEqual(code, 2)
        self.assertIn('has no side "proof"', output)

    def test_new_informal_names_the_result_it_cannot_hold_with(self):
        fake_repo.write_solvable(self.root)
        self._main('new-informal', 'worst_ratio', '--side', 'upper', '--value',
                   '7/4')
        name = 'worst_ratio_upper_7_over_4_informal'
        path = self.root / 'results' / name / 'result.json'
        record = json.loads(path.read_text())
        record.update(review_verdict='APPROVE',
                      review_significance='INCREMENTAL')
        path.write_text(json.dumps(record))
        code, output = self._main('new-informal', 'worst_ratio', '--side',
                                  'lower', '--value', '2')
        self.assertEqual(code, 0)
        self.assertIn(
            f'Note: it cannot hold together with the informal result {name}. '
            'If its review approves it, the two are in conflict, and neither '
            'stands.', output)

    def test_seal_solutions_reports_its_outcome(self):
        outcome = seal_solutions.SealSolutionsOutcome(sealed=('toy:a',),
                                                      failed={'toy:b': 'sorry'})
        with mock.patch.object(seal_solutions,
                               'seal_solutions',
                               return_value=outcome) as sealing:
            code, output = self._main('seal-solutions', '--deliver', 'pr')
        self.assertEqual(code, 1)
        self.assertEqual(json.loads(output)['failed'], {'toy:b': 'sorry'})
        sealing.assert_called_once_with(self.root.resolve(), 'pr')


class BlindReviewTest(fake_repo.TestCase):
    """``blind-review`` prints the review files, the verdict and the grade."""

    def _main(self, *flags: str) -> tuple[int, str, mock.Mock]:
        outcome = blind_review.BlindReview(run_id='r1',
                                           claim='better_bound',
                                           commit='c1',
                                           verdict='REVISE',
                                           grade='KNOWN',
                                           files=('runs/r1/review.md',))
        output = io.StringIO()
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}), \
                mock.patch.object(blind_review, 'blind_review',
                                  return_value=outcome) as review, \
                contextlib.redirect_stdout(output):
            code = cli.main(['blind-review', 'better_bound', *flags])
        return code, output.getvalue(), review

    def test_it_prints_the_outcome(self):
        code, output, review = self._main()
        self.assertEqual(code, 0)
        self.assertEqual(
            json.loads(output), {
                'run_id': 'r1',
                'claim': 'better_bound',
                'commit': 'c1',
                'verdict': 'REVISE',
                'grade': 'KNOWN',
                'files': ['runs/r1/review.md']
            })
        review.assert_called_once_with(self.root.resolve(), 'better_bound',
                                       blind_review.BlindReviewOptions())

    def test_it_passes_its_options_on(self):
        _, _, review = self._main('--commit', 'c1', '--unrestricted', '--bot',
                                  '--allow-unlocked')
        review.assert_called_once_with(
            self.root.resolve(), 'better_bound',
            blind_review.BlindReviewOptions(commit='c1',
                                            permission='unrestricted',
                                            allow_unlocked=True,
                                            bot=True))

    def test_it_delivers_nothing(self):
        with self.assertRaises(SystemExit):
            self._main('--deliver', 'pr')


class SurveyTest(fake_repo.TestCase):
    """``auto-research --survey`` starts a survey and nothing else."""

    def setUp(self):
        super().setUp()
        self.survey = self._patch(survey, 'survey')
        self.rounds = self._patch(research, 'auto_research')

    def _patch(self, module, name: str) -> mock.Mock:
        patcher = mock.patch.object(module, name)
        self.addCleanup(patcher.stop)
        return patcher.start()

    def _main(self, *flags: str, problems=()) -> tuple[int, str, str]:
        self.survey.return_value = survey.SurveyOutcome(run_id='r1',
                                                        branch='agent/x',
                                                        commits=('c1',),
                                                        problems=problems)
        output, errors = io.StringIO(), io.StringIO()
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}), \
                contextlib.redirect_stdout(output), \
                contextlib.redirect_stderr(errors):
            code = cli.main(['auto-research', 'toy', '--survey', *flags])
        return code, output.getvalue(), errors.getvalue()

    def test_survey_passes_its_options_on(self):
        code, output, _ = self._main('--deliver', 'pr', '--bot', '--permission',
                                     'auto')
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(output)['branch'], 'agent/x')
        self.survey.assert_called_once_with(
            self.root.resolve(), 'toy',
            survey.SurveyOptions(permission='auto', deliver='pr', bot=True))
        self.rounds.assert_not_called()

    def test_problems_are_reported(self):
        code, _, errors = self._main(problems=('x.txt changed',))
        self.assertEqual(code, 1)
        self.assertEqual(errors, 'NOT DELIVERED: x.txt changed\n')

    def test_survey_takes_no_candidates(self):
        code, output, _ = self._main('--candidates', '2')
        self.assertEqual(code, 2)
        self.assertIn('takes no --candidates', output)
        self.survey.assert_not_called()

    def test_survey_takes_no_re_review(self):
        with self.assertRaises(SystemExit):
            self._main('--re-review', 'better_bound')
        self.survey.assert_not_called()


class ScoutTest(fake_repo.TestCase):
    """``scout`` prints its outcome and the command to run next."""

    _COMMAND = ('python -m loopgt auto-paper toy --source '
                'notes/sources/toy/a.pdf --questions notes/q.md')

    def _main(self, *flags: str, **fields) -> tuple[int, str, str, mock.Mock]:
        values = {
            'run_id': 'r1',
            'domain': 'toy',
            'questions': 'notes/q.md',
            'report': 'notes/sources/toy/scout.md',
            'kept': 'runs/r1/scout.md',
            'fetched': ('notes/sources/toy/a.pdf',),
            'seed': 'notes/sources/toy/a.pdf',
            'seed_found': True,
            'command': self._COMMAND,
            'problems': (),
            'voided': False,
        }
        outcome = scout.Scout(**{**values, **fields})
        output, errors = io.StringIO(), io.StringIO()
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}), \
                mock.patch.object(scout, 'scout',
                                  return_value=outcome) as started, \
                contextlib.redirect_stdout(output), \
                contextlib.redirect_stderr(errors):
            code = cli.main(['scout', 'toy', *flags])
        return code, output.getvalue(), errors.getvalue(), started

    def test_it_prints_the_outcome_and_the_command_to_run_next(self):
        code, output, errors, started = self._main('--questions', 'notes/q.md')
        self.assertEqual(code, 0)
        self.assertEqual(
            json.loads(output)['fetched'], ['notes/sources/toy/a.pdf'])
        self.assertIn(
            'fetch the texts that it lists under "To fetch by hand". Then '
            f'start the paper:\n  {self._COMMAND}', errors)
        started.assert_called_once_with(self.root.resolve(), 'toy',
                                        'notes/q.md', scout.ScoutOptions())

    def test_it_passes_its_options_on(self):
        _, _, _, started = self._main('--questions', 'notes/q.md',
                                      '--unrestricted', '--bot',
                                      '--allow-unlocked')
        started.assert_called_once_with(
            self.root.resolve(), 'toy', 'notes/q.md',
            scout.ScoutOptions(permission='unrestricted',
                               allow_unlocked=True,
                               bot=True))

    def test_a_seed_to_fetch_problems_and_a_voided_run(self):
        code, _, errors, _ = self._main('--questions', 'q.md', seed_found=False)
        self.assertEqual(code, 0)
        self.assertIn('first (notes/sources/toy/a.pdf, not there yet)', errors)
        code, _, errors, _ = self._main('--questions',
                                        'q.md',
                                        problems=('no report',),
                                        command='')
        self.assertEqual(code, 1)
        self.assertEqual(errors, 'NOT READY: no report\n')
        code, _, _, _ = self._main('--questions',
                                   'q.md',
                                   problems=('voided',),
                                   voided=True)
        self.assertEqual(code, 3)

    def test_it_needs_its_questions(self):
        with self.assertRaises(SystemExit):
            self._main()


class AutoPaperQuestionsTest(fake_repo.TestCase):
    """``auto-paper --questions`` hands the file to the paper."""

    def test_the_file_is_passed_on(self):
        outcome = paper.PaperOutcome(branch='paper/toy-1',
                                     complete=True,
                                     stopped='',
                                     voided=False,
                                     merged=(),
                                     report='A report.')
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}), \
                mock.patch.object(paper, 'auto_paper',
                                  return_value=outcome) as started, \
                contextlib.redirect_stdout(io.StringIO()):
            code = cli.main(['auto-paper', 'toy', '--questions', 'notes/q.md'])
        self.assertEqual(code, 0)
        self.assertEqual(started.call_args.args[2].questions, 'notes/q.md')


class AutoSolveInformalTest(fake_repo.TestCase):
    """``auto-solve --informal`` passes its options on and reports."""

    _RESULT = 'worst_ratio_upper_3_over_2_informal'

    def _main(self, *flags: str, **fields) -> tuple[int, str, str, mock.Mock]:
        outcome = auto_informal.AutoInformalOutcome(**{
            'challenge': 'toy@worst_ratio',
            'attempts': 2,
            **fields
        })
        output, errors = io.StringIO(), io.StringIO()
        with mock.patch.dict(os.environ, {
                'LOOPGT_ROOT': str(self.root),
                **fake_repo.ENVIRON
        }), mock.patch.object(auto_informal,
                              'auto_informal',
                              return_value=outcome) as started, \
                mock.patch.object(auto_solve, 'auto_solve') as solvers, \
                contextlib.redirect_stdout(output), \
                contextlib.redirect_stderr(errors):
            os.environ.pop('LOOPGT_PROFILE', None)
            code = cli.main(['auto-solve', 'worst_ratio', *flags])
            solvers.assert_not_called()
        return code, output.getvalue(), errors.getvalue(), started

    def _delivered(self, **fields) -> auto_informal.InformalDelivered:
        return auto_informal.InformalDelivered(
            **{
                'side': 'upper',
                'result': self._RESULT,
                'value': '3/2',
                'branch': 'agent/informal-worst-ratio-upper-3-over-2',
                'commits': ('a', 'b'),
                'grade': 'INCREMENTAL',
                **fields
            })

    def test_it_passes_its_options_on(self):
        code, output, errors, started = self._main('--informal',
                                                   '--side',
                                                   'upper',
                                                   '--side',
                                                   'lower',
                                                   '--solvers',
                                                   '3',
                                                   '--rounds',
                                                   '4',
                                                   '--budget',
                                                   '10M',
                                                   '--informal-cap',
                                                   'none',
                                                   '--deliver',
                                                   'pr',
                                                   accepted={'upper': {}},
                                                   results=(self._delivered(),))
        self.assertEqual((code, errors), (0, ''))
        self.assertEqual(json.loads(output)['results'][0]['value'], '3/2')
        root, question, options = started.call_args.args
        self.assertEqual((root.resolve(), question),
                         (self.root.resolve(), 'worst_ratio'))
        found = options.scheduler
        self.assertEqual((found.provers, found.rounds, found.sides,
                          found.budget, found.cap, options.deliver),
                         (3, 4, ('upper', 'lower'), 10_000_000, None, 'pr'))
        # Without them, the defaults of the rounds, and the cap of the
        # results that wait.
        _, _, _, started = self._main('--informal', '--informal-cap', '2')
        found = started.call_args.args[2].scheduler
        self.assertEqual((found.provers, found.rounds, found.sides, found.cap),
                         (2, 2, (), 2))
        _, _, _, started = self._main('--informal')
        self.assertEqual(started.call_args.args[2].scheduler.cap, 5)

    def test_it_says_what_was_not_delivered_and_what_to_read(self):
        code, _, errors, _ = self._main(
            '--informal',
            accepted={
                'lower': {},
                'upper': {}
            },
            results=(self._delivered(
                conflict='worst_ratio_lower_8_over_5_informal',
                problems=('a source record is not complete',)),),
            not_delivered={
                'worst_ratio_lower_5_over_4_informal': 'the checks have not '
                                                       'been tested'
            })
        self.assertEqual(code, 1)
        self.assertEqual(errors.splitlines(), [
            'NOT DELIVERED: worst_ratio_lower_5_over_4_informal: the checks '
            'have not been tested',
            f'READ: {self._RESULT}: a source record is not complete',
            f'IN CONFLICT: {self._RESULT} cannot hold together with the '
            'informal result worst_ratio_lower_8_over_5_informal: a person '
            'reads both'
        ])

    def test_no_draft_and_no_round_are_reported(self):
        code, _, errors, _ = self._main('--informal')
        self.assertEqual(code, 1)
        self.assertEqual(
            errors, 'NO DRAFT ACCEPTED after 2 attempt(s) on toy@worst_ratio. '
            'What the provers tried and what stopped each draft stays in '
            'runs/solve/toy@worst_ratio.informal.json.\n')
        code, _, errors, _ = self._main('--informal', refused='the cap is 5')
        self.assertEqual((code, errors), (1, 'NOT STARTED: the cap is 5\n'))

    def test_its_flags_go_with_informal_only(self):
        code, output, _, started = self._main('--side', 'upper',
                                              '--informal-cap', '3')
        self.assertEqual(code, 2)
        self.assertIn(
            'error: --side and --informal-cap: only with --informal, which '
            'runs Informal Provers in place of Solvers', output)
        with self.assertRaises(SystemExit):
            self._main('--informal', '--informal-cap', 'few')
        with self.assertRaises(SystemExit):
            self._main('--informal', '--informal-cap', '-1')
        started.assert_not_called()

    def test_the_estimate_starts_nothing(self):
        fake_repo.write_solvable(self.root)
        code, output, _, started = self._main('--informal', '--side', 'upper',
                                              '--solvers', '1', '--estimate')
        self.assertEqual(code, 0)
        self.assertIn(
            'toy@worst_ratio: a round starts 1 Informal Prover(s), in the '
            'direction(s) upper: about ', output)
        self.assertIn('Nothing would be delivered now: ', output)
        started.assert_not_called()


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


class BotCommandsTest(fake_repo.TestCase):
    """The ``bot`` commands, which ``bot_cli`` adds to the parser."""

    def _main(self, *argv: str) -> tuple[int, str]:
        output = io.StringIO()
        with mock.patch.dict(
                os.environ, {
                    'LOOPGT_ROOT': str(self.root),
                    'LOOPGT_BOT_DIR': str(self.root / 'no_bot'),
                }), contextlib.redirect_stdout(output):
            code = cli.main(list(argv))
        return code, output.getvalue()

    def test_credential_store_and_erase_do_nothing(self):
        for action in ('store', 'erase'):
            with self.subTest(action=action):
                self.assertEqual(self._main('bot', 'credential', action),
                                 (0, ''))

    def test_commands_without_a_bot_say_how_to_set_one_up(self):
        for argv in (('token',), ('status',), ('credential', 'get'),
                     ('install', '--repo', 'owner/name')):
            with self.subTest(argv=argv):
                code, output = self._main('bot', *argv)
                self.assertEqual(code, 2)
                self.assertIn('no bot is set up in', output)
                self.assertIn('bot create', output)


class AuditTest(fake_repo.TestCase):
    """The ``audit`` command: what it passes to the audit."""

    def _jobs(self, *flags: str) -> int:
        fake_repo.write_domain(self.root)
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}), \
                mock.patch.object(lean_audit, 'audit',
                                  return_value=[]) as audit, \
                contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(io.StringIO()):
            cli.main(['audit', 'toy', *flags])
        return audit.call_args.kwargs['jobs']

    def test_the_checks_run_one_after_the_other_by_default(self):
        self.assertEqual(self._jobs(), 1)

    def test_jobs_sets_how_many_checks_run_at_the_same_time(self):
        self.assertEqual(self._jobs('--jobs', '4'), 4)


if __name__ == '__main__':
    unittest.main()
