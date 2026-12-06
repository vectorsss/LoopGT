"""Tests for loopgt.cli: the owner's commands on seals and records, and
what ``levels`` and ``status`` say of a stale seal."""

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
from loopgt.records import scaffold
from tests import fake_repo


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


if __name__ == '__main__':
    unittest.main()
