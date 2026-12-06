"""Tests for loopgt.cli: how flags and environment combine."""

import contextlib
import functools
import io
import json
import os
import unittest
from unittest import mock

from loopgt import cli
from loopgt.core import attestations
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.pipelines import blind_review
from loopgt.pipelines import challenge
from loopgt.pipelines import interruption
from loopgt.pipelines import limit_wait
from loopgt.pipelines import research
from loopgt.pipelines import research_outcome
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import revision
from loopgt.pipelines import survey
from loopgt.records import scaffold
from tests import fake_repo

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
        auto.assert_called_once_with(
            self.root.resolve(), 'toy', 'worst_ratio',
            challenge.ChallengeOptions(max_rounds=2,
                                       kind='conjecture',
                                       permission=None,
                                       deliver='pr'))


class SealCommandsTest(fake_repo.TestCase):
    """The owner's commands on seals and records, and what ``levels`` and
    ``status`` say of a stale seal."""

    _UNIT = 'toy@worst_ratio'
    _LEAN = 'lean/LoopGT/Domains/Toy'
    _SOLUTION = 'worst_ratio_lower_17_over_12'
    _THEOREM = 'LoopGT.Toy.WorstRatioLower17Over12.solution'

    def _main(self, *argv: str) -> tuple[int, str]:
        """Runs a command, with a fake Lean for what builds and audits."""
        output = io.StringIO()
        lean = {'runner': fake_repo.lean_from_proved_file}
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}), \
                mock.patch.object(seal, 'seal', functools.partial(
                    seal.seal, **lean)), \
                mock.patch.object(seal, 'attest', functools.partial(
                    seal.attest, **lean)), \
                contextlib.redirect_stdout(output):
            code = cli.main(list(argv))
        return code, output.getvalue()

    def _lines(self, *argv: str) -> list[str]:
        code, output = self._main(*argv)
        self.assertEqual(code, 0, output)
        return output.splitlines()

    def _status(self, result_id: str, status: str) -> None:
        path = self.root / 'results' / result_id / 'result.json'
        record = json.loads(path.read_text())
        record['status'] = status
        path.write_text(json.dumps(record))

    def _sealed_solution(self) -> str:
        """Seals a solution of a sealed, calibrated challenge; returns the
        key of the calibration it relies on."""
        fake_repo.write_solvable(self.root)
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        (self.root / fake_repo.PROVED_FILE).write_text(f'{self._THEOREM}\n')
        entry = seal.seal_derived(self.root,
                                  f'toy:{self._SOLUTION}',
                                  runner=fake_repo.lean_from_proved_file)
        self._status(self._SOLUTION, 'verified')
        [key] = entry['relies_on']
        return key

    def _claims_on_a_challenge(self) -> None:
        """A sealed Setup, a challenge sealed with the build skipped, and a
        sealed claim that imports it."""
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        fake_repo.write_question(self.root)
        fake_repo.write_challenge(
            self.root, record=fake_repo.challenge_record(calibrated=False))
        seal.seal(self.root,
                  self._UNIT,
                  fake_repo.review(self.root, self._UNIT).run_id,
                  skip_build=True)
        fake_repo.write_claim(self.root)
        (self.root / f'{self._LEAN}/Claims/BetterBound.lean').write_text(
            'module\n\npublic import LoopGT.Domains.Toy.Challenges.WorstRatio'
            '\n\ndef Stmt_claim : Prop := True\n')
        seal.seal(self.root,
                  'toy:better_bound',
                  fake_repo.review(self.root, 'toy:better_bound').run_id,
                  runner=fake_repo.lean_ok)
        (self.root / 'results' / 'better_bound' / 'result.json').write_text(
            fake_repo.result_record('APPROVE',
                                    grade='INCREMENTAL',
                                    status='verified'))

    def test_seal_says_whether_it_recorded_a_calibration(self):
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        fake_repo.write_question(self.root)
        fake_repo.write_challenge(self.root)
        run = fake_repo.review(self.root, self._UNIT).run_id
        lines = self._lines('seal', self._UNIT, '--review-run', run)
        [key] = freeze.read_lock(self.root).attestations
        self.assertEqual(lines[-1], f'recorded its calibration as {key}')
        # A record of origin seal counts for the seal that made it alone.
        seal.unseal(self.root, self._UNIT)
        run = fake_repo.review(self.root, self._UNIT).run_id
        lines = self._lines('seal', self._UNIT, '--review-run', run,
                            '--skip-build')
        self.assertTrue(lines[-1].startswith('it is not calibrated: '))

    def test_attest_publishes_the_run_that_its_record_rests_on(self):
        self._claims_on_a_challenge()
        fake_repo.calibrate(self.root, kind='bound')
        run = fake_repo.review(self.root,
                               self._UNIT,
                               review_kind='calibration',
                               publish=False).run_id
        lines = self._lines('attest', self._UNIT, '--review', run)
        self.assertIn(
            f'published review run {run} in domains/toy/runs/ and '
            'domains/toy/runs.json: commit them with sealed.lock', lines)
        self.assertTrue(
            (self.root / 'domains/toy/runs' / run / 'run.json').is_file())
        self.assertIsNone(seal.uncalibrated(self.root, self._UNIT))
        # The record of runs and the published files have their form.
        self.assertNotIn('domains/toy/runs', self._main('status')[1])

    def test_attest_records_a_calibration_beside_the_seal(self):
        self._claims_on_a_challenge()
        units = freeze.read_seals(self.root)
        fake_repo.calibrate(self.root, kind='bound')
        run = fake_repo.review(self.root, self._UNIT,
                               review_kind='calibration').run_id
        with self.assertRaises(SystemExit):
            self._main('attest', self._UNIT, '--review-run', run)
        lines = self._lines('attest', self._UNIT, '--review', run)
        [key] = freeze.read_lock(self.root).attestations
        self.assertTrue(key.startswith(f'{self._UNIT}/calibration/'))
        self.assertIn(
            f'recorded the calibration of {self._UNIT} as {key}. Its seal did '
            'not change, so what imports it keeps its level.', lines)
        self.assertEqual(freeze.read_seals(self.root), units)
        code, output = self._main('attest', self._UNIT, '--review', run)
        self.assertEqual(code, 2)
        self.assertIn('error: toy@worst_ratio has a calibration in force',
                      output)
        # Sealed again on the same content, it keeps its calibration.
        seal.unseal(self.root, self._UNIT)
        run = fake_repo.review(self.root, self._UNIT).run_id
        lines = self._lines('seal', self._UNIT, '--review-run', run,
                            '--skip-build')
        self.assertEqual(lines[-1],
                         'its calibration recorded before counts for it')

    def test_unseal_names_the_seals_it_leaves_stale(self):
        self._claims_on_a_challenge()
        self.assertIn('toy:better_bound\tagent', self._lines('levels'))
        lines = self._lines('unseal', self._UNIT)
        self.assertIn(
            'Stale now: these seals import its files, until it is sealed '
            'again with the same files:', lines)
        self.assertIn('  toy:better_bound (its result: verified)', lines)
        # The order of the stages that pass the gate: the results first.
        self.assertEqual(lines[-2:], [
            '  1. set the status of the other results to "candidate" '
            '(toy:better_bound), then `python -m loopgt status --write`;',
            '  2. this change. Keep it out of the trees of the steps before: '
            'undo it (`git checkout -- sealed.lock`), and run this command '
            'again after them.'
        ])
        self.assertFalse(any('seal-solutions' in line for line in lines))
        levels = self._lines('levels')
        self.assertIn(f'{self._UNIT}\tdraft', levels)
        self.assertIn(
            'toy:better_bound\tdraft\t(stale: toy:better_bound: '
            f'{self._UNIT}, which it imports, is not sealed or frozen)', levels)
        _, output = self._main('status')
        self.assertIn(
            '  better_bound (verified): toy:better_bound: '
            f'{self._UNIT}, which it imports, is not sealed or frozen', output)
        # Sealed again with the same files, the claim is fresh again.
        seal.seal(self.root,
                  self._UNIT,
                  fake_repo.review(self.root, self._UNIT).run_id,
                  skip_build=True)
        self.assertIn('toy:better_bound\tagent', self._lines('levels'))
        _, output = self._main('status')
        self.assertNotIn('Stale', output)

    def test_unseal_without_dependents_names_none(self):
        self._claims_on_a_challenge()
        lines = self._lines('unseal', 'toy:better_bound')
        self.assertFalse(any(line.startswith('Stale') for line in lines))

    def test_revoke_names_the_solutions_it_leaves_stale(self):
        key = self._sealed_solution()
        solution = f'toy:{self._SOLUTION}'
        self.assertIn(f'{solution}\tagent', self._lines('levels'))
        with fake_repo.at('2027-01-01T00:00:00+00:00'):
            lines = self._lines('revoke', key, '--reason',
                                'Its distinguishing target is wrong.')
        revoke = f'{self._UNIT}/revoke/20270101T000000Z'
        self.assertEqual(lines[0],
                         f'recorded {revoke}: {key} no longer counts.')
        self.assertTrue(lines[1].startswith(
            f'{self._UNIT} is not calibrated now (no calibration of '))
        # The owner records a new calibration: no pipeline does.
        self.assertTrue(
            lines[1].endswith(
                'no solution of it is sealed until a new calibration of it is '
                'recorded. The owner records one by hand, on a new review of '
                f'its calibration alone: `python -m loopgt attest {self._UNIT} '
                '--review <run>` (docs/review_modes.md, "What `attest` '
                'requires").'), lines[1])
        self.assertIn(f'Stale now: these seals relied on {key}:', lines)
        self.assertIn(f'  {solution} (a solution; its result: verified)', lines)
        self.assertEqual(lines[-2:], [
            '  1. set the status of the solutions to "candidate" '
            f'({solution}), then `python -m loopgt status --write`;',
            '  2. this change. Keep it out of the trees of the steps before: '
            'undo it (`git checkout -- sealed.lock`), and run this command '
            'again after them.'
        ])
        # No new seal of a solution follows a revoke: its challenge is not
        # calibrated.
        self.assertFalse(any('seal-solutions' in line for line in lines))
        self.assertEqual(
            freeze.read_lock(self.root).attestations[revoke]['reason'],
            'Its distinguishing target is wrong.')
        self.assertIn(
            f'{solution}\tdraft\t(stale: {solution}: {key}, which it relies '
            'on, is no longer effective)', self._lines('levels'))
        code, output = self._main('revoke', key, '--reason', 'Again.')
        self.assertEqual(code, 2)
        self.assertIn(f'error: {key} is revoked already', output)
        with self.assertRaises(SystemExit):
            self._main('revoke', key)

    def test_unseal_names_no_seal_that_stays_fresh(self):
        # The Setup is frozen as well as sealed: what imports it keeps the
        # level human, and nothing is stale.
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        (self.root / 'FROZEN').write_text(
            'domains/toy/domain.json\n'
            f'{self._LEAN}/Setup.lean\n{self._LEAN}/Statements.lean\n')
        freeze.lock(self.root)
        fake_repo.write_claim(self.root)
        (self.root / f'{self._LEAN}/Claims/BetterBound.lean').write_text(
            'module\n\npublic import LoopGT.Domains.Toy.Setup\n\n'
            'def Stmt_claim : Prop := True\n')
        seal.seal(self.root,
                  'toy:better_bound',
                  fake_repo.review(self.root, 'toy:better_bound').run_id,
                  runner=fake_repo.lean_ok)
        (self.root / 'results' / 'better_bound' / 'result.json').write_text(
            fake_repo.result_record('APPROVE',
                                    grade='INCREMENTAL',
                                    status='verified'))
        lines = self._lines('unseal', 'toy')
        self.assertIn(
            'These rest on it but stay fresh, as what they import is frozen: '
            'toy:better_bound.', lines)
        self.assertFalse(any(line.startswith('Stale') for line in lines))
        self.assertFalse(any('candidate' in line for line in lines))
        self.assertIn('toy:better_bound\tagent', self._lines('levels'))

    def test_unseal_of_results_that_the_ledger_does_not_check(self):
        self._claims_on_a_challenge()
        self._status('better_bound', 'candidate')
        lines = self._lines('unseal', self._UNIT)
        self.assertIn('  toy:better_bound (its result: candidate)', lines)
        self.assertEqual(
            lines[-1], 'No result of theirs has a status that the ledger '
            'checks on a stale specification, so this change can be committed '
            'as it is.')

    def test_revoke_names_no_solution_that_an_equal_record_keeps_fresh(self):
        key = self._sealed_solution()
        solution = f'toy:{self._SOLUTION}'
        # Sealed again on the same files, the challenge has a new record of
        # the same bytes, which counts for the solution in the old one's place.
        seal.unseal(self.root, self._UNIT)
        with fake_repo.at('2027-01-01T00:00:00+00:00'):
            seal.seal(self.root,
                      self._UNIT,
                      fake_repo.review(self.root, self._UNIT).run_id,
                      runner=fake_repo.lean_from_proved_file)
        with fake_repo.at('2027-01-02T00:00:00+00:00'):
            lines = self._lines('revoke', key, '--reason', 'The old one.')
        self.assertIn(
            'These rest on it but stay fresh, as a record of the same bytes '
            f'counts in its place: {solution}.', lines)
        self.assertFalse(any(line.startswith('Stale') for line in lines))
        self.assertEqual(seal.stale(self.root, solution), [])

    def test_stale_reasons_are_shown_once_per_unit(self):
        # The solution imports two files of its challenge: the core gives
        # the same reason for each.
        self._sealed_solution()
        solution = f'toy:{self._SOLUTION}'
        seal.unseal(self.root, self._UNIT)
        reason = f'{self._UNIT}, which it imports, is not sealed or frozen'
        self.assertEqual(seal.stale(self.root, solution).count(reason), 2)
        code, output = self._main('levels')
        self.assertEqual(code, 0)
        self.assertEqual(output.count(reason), 1)
        code, output = self._main('status')
        self.assertEqual(code, 1)
        # Once in the list of stale results, once in the ledger's problem.
        self.assertEqual(
            output.count(f'  {self._SOLUTION} (verified): {solution}: '
                         f'{reason}\n'), 1)
        self.assertEqual(output.count(reason), 2)

    def test_levels_refuses_a_lock_that_does_not_parse(self):
        fake_repo.write_solvable(self.root)
        (self.root / 'sealed.lock').write_text('<<<<<<< HEAD\n{}\n')
        code, output = self._main('levels')
        self.assertEqual(code, 2)
        self.assertEqual(output.splitlines(), [
            'error: sealed.lock is unreadable: Expecting value: line 1 column '
            '1 (char 0). Repair it: `python -m loopgt freeze check` reports '
            'it too'
        ])

    def test_attest_fails_when_its_run_is_not_published(self):
        self._claims_on_a_challenge()
        fake_repo.calibrate(self.root, kind='bound')
        run = fake_repo.review(self.root,
                               self._UNIT,
                               review_kind='calibration',
                               publish=False).run_id
        (self.root / 'domains/toy/runs.json').write_text('not json\n')
        code, output = self._main('attest', self._UNIT, '--review', run)
        self.assertEqual(code, 1)
        self.assertIn(
            f'error: review run {run} is not published in domains/toy: ',
            output)
        self.assertIn(f'python -m loopgt record-runs {self._UNIT} {run}\n',
                      output)
        [key] = freeze.read_lock(self.root).attestations
        self.assertIn(
            f'recorded the calibration of {self._UNIT} as {key}, which does '
            'not count: ', output)
        self.assertNotIn('keeps its level', output)
        self.assertIsNotNone(seal.uncalibrated(self.root, self._UNIT))

    def test_seal_fails_when_its_run_is_not_published(self):
        fake_repo.write_domain(self.root)
        run = fake_repo.review(self.root, 'toy', publish=False).run_id
        (self.root / 'domains/toy/runs.json').write_text('not json\n')
        code, output = self._main('seal', 'toy', '--review-run', run)
        self.assertEqual(code, 1)
        self.assertIn('sealed toy at review level "agent"', output)
        self.assertIn(f'python -m loopgt record-runs toy {run}\n', output)

    def test_migrate_seals_checks_then_migrates_once(self):
        fake_repo.write_domain(self.root)
        fake_repo.legacy_seal(self.root, 'toy')
        fake_repo.write_question(self.root)
        fake_repo.write_challenge(self.root, legacy=True)
        (self.root / f'{self._LEAN}/Challenges/WorstRatio.lean').write_text(
            'module\n\npublic import LoopGT.Domains.Toy.Setup\n\n'
            'def lower (c : Rat) : Prop := True\n')
        fake_repo.legacy_seal(self.root, self._UNIT)
        fake_repo.init_git(self.root)
        before = (self.root / 'sealed.lock').read_text()
        # The trusted revision is origin/main, unless the owner names one.
        code, output = self._main('migrate-seals', '--check')
        self.assertEqual(code, 2)
        self.assertEqual(
            output, 'error: origin/main names no commit here, so the history '
            'of the seals cannot be compared with it. The owner fetches it '
            'first (`git fetch origin`), or names another trusted revision '
            'with --ref.\n')
        lines = self._lines('migrate-seals', '--check', '--ref', 'HEAD')
        self.assertEqual(lines[:2],
                         ['Checked: nothing changed.', 'It would change:'])
        self.assertIn(
            f'  {self._UNIT}\t{self._LEAN}/Setup.lean\tunverifiable\tits '
            'review run names no commit', lines)
        self.assertEqual((self.root / 'sealed.lock').read_text(), before)
        lines = self._lines('migrate-seals', '--ref', 'HEAD')
        self.assertEqual(lines[0], 'Changed:')
        self.assertTrue(lines[-1].startswith('Next: `python -m loopgt status '
                                             '--write`'))
        found = freeze.read_lock(self.root)
        self.assertEqual(found.schema, 2)
        [record] = found.attestations.values()
        self.assertEqual(record['origin'], attestations.MIGRATE)
        self.assertEqual(
            self._lines('migrate-seals', '--ref', 'HEAD'),
            ['Nothing to migrate: every seal records its imports.'])

    def test_migrate_seals_refuses_on_changed_files(self):
        fake_repo.write_domain(self.root)
        fake_repo.legacy_seal(self.root, 'toy')
        fake_repo.init_git(self.root)
        (self.root / f'{self._LEAN}/Setup.lean').write_text('changed\n')
        code, output = self._main('migrate-seals', '--accept', 'toy', '--ref',
                                  'HEAD')
        self.assertEqual(code, 1)
        self.assertTrue(output.startswith('REFUSED: nothing changed.\n'))
        self.assertIn('MODIFIED (sealed)', output)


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


if __name__ == '__main__':
    unittest.main()
