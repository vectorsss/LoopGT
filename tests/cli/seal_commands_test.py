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


class _SealsTestCase(fake_repo.TestCase):
    """A fake repository and the helpers of the commands on seals."""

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

    def _claim_on_the_setup(self) -> None:
        """A sealed Setup, and a sealed claim that imports its Setup.lean,
        whose result is verified."""
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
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


class SealCommandsTest(_SealsTestCase):
    """``seal``, ``attest`` and ``migrate-seals``: what they record, publish
    and say."""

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

    def test_seal_says_when_a_seal_is_stale_from_the_start(self):
        # The claim imports a challenge that is still a draft.
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        fake_repo.write_question(self.root)
        fake_repo.write_challenge(self.root)
        fake_repo.write_claim(self.root)
        (self.root / f'{self._LEAN}/Claims/BetterBound.lean').write_text(
            'module\n\npublic import LoopGT.Domains.Toy.Challenges.WorstRatio'
            '\n\ndef Stmt_claim : Prop := True\n')
        lines = self._lines(
            'seal', 'toy:better_bound', '--review-run',
            fake_repo.review(self.root, 'toy:better_bound').run_id)
        self.assertIn(
            'It is stale from the start, so the results that rest on it count '
            'as drafts until what it rests on is sealed or frozen with the '
            'bytes that its seal records (docs/review_modes.md, "Stale '
            f'seals"): {self._UNIT}, which it imports, is not sealed or frozen',
            lines)

    def test_a_published_run_with_an_unreadable_record_of_runs(self):
        self._claims_on_a_challenge()
        fake_repo.calibrate(self.root, kind='bound')
        run = fake_repo.review(self.root, self._UNIT,
                               review_kind='calibration').run_id
        record = self.root / 'domains/toy/runs.json'
        record.write_text('not json\n')
        code, output = self._main('attest', self._UNIT, '--review', run)
        # The record counts, as its run is published: only the record of
        # runs needs a repair.
        self.assertEqual(code, 0, output)
        self.assertIn('error: domains/toy/runs.json cannot be read: ', output)
        self.assertIn(
            f'Review run {run} is published in domains/toy/runs/ already, so '
            'what rests on it counts, but the gate refuses a record of runs '
            'that it cannot read: repair the record before you commit.', output)
        self.assertNotIn('is not published', output)
        self.assertNotIn('does not count', output)
        self.assertIsNone(seal.uncalibrated(self.root, self._UNIT))
        # And seal, on a run that is published.
        seal.unseal(self.root, 'toy:better_bound')
        run = fake_repo.review(self.root, 'toy:better_bound',
                               publish=True).run_id
        record.write_text('not json\n')
        (self.root / 'results/better_bound/runs.json').write_text('not json\n')
        code, output = self._main('seal', 'toy:better_bound', '--review-run',
                                  run)
        self.assertEqual(code, 0, output)
        self.assertIn('error: results/better_bound/runs.json cannot be read',
                      output)

    def test_attest_again_is_the_owners_flag(self):
        with mock.patch.object(seal,
                               'attest',
                               return_value=('k', {})) as attest, \
                mock.patch.object(seal, 'uncalibrated', return_value=None), \
                mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}), \
                contextlib.redirect_stdout(io.StringIO()):
            fake_repo.write_domain(self.root)
            self.assertEqual(
                cli.main(['attest', self._UNIT, '--review', 'r', '--again']), 0)
            self.assertEqual(cli.main(['attest', self._UNIT, '--review', 'r']),
                             0)
        self.assertEqual(attest.call_args_list, [
            mock.call(mock.ANY, self._UNIT, 'r', again=True),
            mock.call(mock.ANY, self._UNIT, 'r')
        ])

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


class StaleSealsTest(_SealsTestCase):
    """``unseal`` and ``revoke``, and what ``levels`` and ``status`` say of a
    stale seal."""

    def test_unseal_names_the_seals_it_leaves_stale(self):
        self._claims_on_a_challenge()
        self.assertIn('toy:better_bound\tagent', self._lines('levels'))
        lines = self._lines('unseal', self._UNIT)
        self.assertIn(
            f'Stale now, until {self._UNIT} is sealed or frozen again with the '
            'bytes they import:', lines)
        # What the claim imports of the challenge: its Lean file alone.
        self.assertIn(
            '  toy:better_bound (its result: verified): it imports '
            f'{self._LEAN}/Challenges/WorstRatio.lean', lines)
        self.assertIn(
            f'Seal or freeze {self._UNIT} again in this change, with the files '
            'they import as they are, a challenge with its build, and they '
            'stay fresh: nothing is lowered. A change that alters one of those '
            'files leaves the seals that import it stale. The ledger refuses '
            '"verified", "approved" and "accepted" on a stale specification, '
            'and the gate checks every stage on its own tree, so the results '
            'are lowered before the change, each step in a stage or a pull '
            'request of its own, in this order (docs/review_modes.md, "Stale '
            'seals"):', lines)
        # The order of the stages that pass the gate: the results first.
        self.assertEqual(lines[-2:], [
            '  1. set the status of each of the other results '
            '(toy:better_bound) that imports a file that this change alters to '
            '"candidate", then `python -m loopgt status --write`;',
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
        self.assertIn(
            '  toy:better_bound (its result: candidate): it imports '
            f'{self._LEAN}/Challenges/WorstRatio.lean', lines)
        self.assertEqual(
            lines[-1], 'No result of theirs has a status that the ledger '
            'checks on a stale specification, so this change can be committed '
            'as it is.')

    def test_a_checker_added_to_a_sealed_setup_keeps_its_claims(self):
        # docs/domain_packs.md, "Adding a checker later": unseal, the new
        # checker and fixtures, a new review of the Setup and seal go
        # together, and the claim on Setup.lean stays fresh.
        self._claim_on_the_setup()
        lines = self._lines('unseal', 'toy')
        self.assertIn(
            '  toy:better_bound (its result: verified): it imports '
            f'{self._LEAN}/Setup.lean', lines)
        self.assertTrue(
            any(
                line.startswith('Seal or freeze toy again in this change, '
                                'with the files they import as they are')
                for line in lines), lines)
        fake_repo.write_checkers(self.root)
        lines = self._lines('seal', 'toy', '--review-run',
                            fake_repo.review(self.root, 'toy').run_id)
        self.assertFalse(any('stale' in line for line in lines))
        self.assertIn('domains/toy/checkers.py',
                      freeze.read_seals(self.root)['toy']['files'])
        self.assertEqual(seal.stale(self.root, 'toy:better_bound'), [])
        self.assertIn('toy:better_bound\tagent', self._lines('levels'))
        self.assertNotIn('stale', self._main('status')[1])
        # A change that alters the file that it imports leaves it stale, and
        # the ledger refuses its status: it is lowered first.
        seal.unseal(self.root, 'toy')
        (self.root / f'{self._LEAN}/Setup.lean').write_text('def setup := 2\n')
        self._lines('seal', 'toy', '--review-run',
                    fake_repo.review(self.root, 'toy').run_id)
        self.assertEqual(seal.stale(self.root, 'toy:better_bound'), [
            f'{self._LEAN}/Setup.lean, which it imports, changed after its '
            'seal'
        ])
        self.assertIn(
            'status "verified" rests on a specification that is '
            'stale',
            self._main('status')[1])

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
                '--review <run>`, with `--again` if its material is still what '
                'the revoke withdrew (docs/review_modes.md, "What `attest` '
                'requires").'), lines[1])
        self.assertIn('Stale now, as what they rely on no longer counts:',
                      lines)
        self.assertIn(
            f'  {solution} (a solution; its result: verified): {key}, which '
            'it relies on, is no longer effective', lines)
        self.assertEqual(lines[-2:], [
            f'  1. set the status of the solutions ({solution}) to '
            '"candidate", then `python -m loopgt status --write`;',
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

    def test_revoke_of_a_replacement_names_the_solution_it_leaves_stale(self):
        key = self._sealed_solution()
        solution = f'toy:{self._SOLUTION}'
        # Sealed again on the same files, the challenge has a new record of
        # the same bytes, which counts for the solution in the old one's
        # place, though the solution names the old one.
        seal.unseal(self.root, self._UNIT)
        with fake_repo.at('2027-01-01T00:00:00+00:00'):
            seal.seal(self.root,
                      self._UNIT,
                      fake_repo.review(self.root, self._UNIT).run_id,
                      runner=fake_repo.lean_from_proved_file)
        self.assertEqual(seal.stale(self.root, solution), [])
        replacement = f'{self._UNIT}/calibration/20270101T000000Z'
        with fake_repo.at('2027-01-02T00:00:00+00:00'):
            lines = self._lines('revoke', replacement, '--reason', 'Wrong.')
        # What the revoke leaves stale is named, whatever key its seal names.
        self.assertIn(
            f'  {solution} (a solution; its result: verified): {key}, which '
            'it relies on, is no longer effective', lines)
        self.assertEqual(
            lines[-2], f'  1. set the status of the solutions ({solution}) to '
            '"candidate", then `python -m loopgt status --write`;')

    def test_a_revoke_that_leaves_nothing_stale_names_nothing(self):
        fake_repo.write_solvable(self.root)
        [key] = freeze.read_lock(self.root).attestations
        lines = self._lines('revoke', key, '--reason', 'Wrong.')
        self.assertFalse(any(line.startswith('Stale') for line in lines))
        self.assertFalse(any('candidate' in line for line in lines))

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

    def test_unseal_and_revoke_refuse_a_lock_that_does_not_parse(self):
        fake_repo.write_solvable(self.root)
        (self.root / 'sealed.lock').write_text('<<<<<<< HEAD\n{}\n')
        for argv in (('unseal', 'toy'), ('revoke', f'{self._UNIT}/x',
                                         '--reason', 'Why.')):
            with self.subTest(argv=argv):
                code, output = self._main(*argv)
                self.assertEqual(code, 2)
                self.assertTrue(
                    output.startswith('error: sealed.lock is unreadable: '),
                    output)

    def test_status_refuses_a_lock_that_does_not_parse(self):
        fake_repo.write_solvable(self.root)
        (self.root / 'sealed.lock').write_text('<<<<<<< HEAD\n{}\n')
        for argv in (('status',), ('status', '--write')):
            with self.subTest(argv=argv):
                code, output = self._main(*argv)
                self.assertEqual(code, 2)
                self.assertEqual(output.splitlines(), [
                    'error: sealed.lock is unreadable: Expecting value: line 1 '
                    'column 1 (char 0). Repair it: `python -m loopgt freeze '
                    'check` reports it too'
                ])
        self.assertFalse((self.root / 'results' / 'README.md').exists())


if __name__ == '__main__':
    unittest.main()
