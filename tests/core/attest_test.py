"""Tests for the evidence that seal.attest records beside a seal."""

import json
import unittest

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from tests import fake_lean
from tests import fake_repo

_UNIT = 'toy@worst_ratio'
_LEAN = 'lean/LoopGT/Domains/Toy'
_STATEMENTS = f'{_LEAN}/Challenges/WorstRatio/Calibration.lean'
_CLAIMS = ('first_claim', 'second_claim')
_LATER = '2027-01-01T00:00:00+00:00'
_LATEST = '2027-01-02T00:00:00+00:00'


class AttestTestCase(fake_repo.TestCase):
    """A challenge sealed without a calibration, which two sealed claims
    import, as the challenge of the incident of 2026-12-05 was."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        self._seal('toy')
        fake_repo.write_challenge(
            self.root, record=fake_repo.challenge_record(calibrated=False))
        (self.root / f'{_LEAN}/Challenges/WorstRatio.lean').write_text(
            'module\n\npublic import LoopGT.Domains.Toy.Setup\n\n'
            'def lower (c : Rat) : Prop := True\n')
        self._seal(_UNIT, skip_build=True)
        for claim in _CLAIMS:
            fake_repo.write_claim(self.root, claim=claim)
            camel = ''.join(part.capitalize() for part in claim.split('_'))
            (self.root / f'{_LEAN}/Claims/{camel}.lean').write_text(
                'module\n\npublic import '
                'LoopGT.Domains.Toy.Challenges.WorstRatio\n\n'
                'def Stmt_claim : Prop := True\n')
            self._seal(f'toy:{claim}')

    def _seal(self, unit: str, **kwargs) -> dict:
        return seal.seal(self.root,
                         unit,
                         fake_repo.review(self.root, unit).run_id,
                         runner=fake_repo.lean_from_proved_file,
                         **kwargs)

    def _levels(self) -> list[str]:
        return [seal.result_level(self.root, 'toy', claim) for claim in _CLAIMS]

    def _review(self, **kwargs) -> run_record.RunRecord:
        return fake_repo.review(self.root,
                                _UNIT,
                                review_kind='calibration',
                                **kwargs)

    def _attest(self, record: run_record.RunRecord | None = None, **kwargs):
        record = record or self._review()
        return seal.attest(self.root,
                           _UNIT,
                           record.run_id,
                           runner=kwargs.pop('runner',
                                             fake_repo.lean_from_proved_file),
                           **kwargs)


class AttestTest(AttestTestCase):
    """What ``attest`` records, and what it never changes."""

    def test_a_calibration_attested_after_the_seal(self):
        units = freeze.read_seals(self.root)
        self.assertEqual(self._levels(), [seal.AGENT, seal.AGENT])
        self.assertIn('no calibration', seal.uncalibrated(self.root, _UNIT))
        fake_repo.calibrate(self.root, kind='bound')
        # The material is not content: adding it changes no level.
        self.assertEqual(self._levels(), [seal.AGENT, seal.AGENT])
        self.assertEqual(freeze.check(self.root), [])
        run = self._review()
        self.assertEqual(run.review_kind, 'calibration')
        self.assertEqual(sorted(run.reviewed_files), [
            'domains/toy/challenges/worst_ratio.json',
            'domains/toy/challenges/worst_ratio/calibration.json',
            f'{_LEAN}/Challenges/WorstRatio.lean', _STATEMENTS
        ])
        self.assertEqual(
            run.review_sha256,
            freeze.digest(
                self.root /
                challenges.calibration_review_file('toy', 'worst_ratio')))
        key, record = self._attest(run)
        self.assertTrue(key.startswith(f'{_UNIT}/calibration/'))
        self.assertEqual(record['origin'], 'attest')
        self.assertEqual(record['content'], units[_UNIT]['files'])
        self.assertEqual(
            record['review']['file'],
            'domains/toy/challenges/worst_ratio/calibration_review_agent.md')
        lock = freeze.read_lock(self.root)
        self.assertEqual(lock.units, units)
        self.assertEqual(lock.attestations, {key: record})
        self.assertIsNone(seal.uncalibrated(self.root, _UNIT))
        self.assertEqual(self._levels(), [seal.AGENT, seal.AGENT])
        self.assertEqual(freeze.check(self.root), [])
        self.assertIn(_STATEMENTS, freeze.protected_files(self.root))
        # The founding review file stays as it was sealed, and protected.
        self.assertIn('domains/toy/challenges/worst_ratio_review_agent.md',
                      freeze.protected_files(self.root))

    def test_a_record_counts_once_its_review_run_is_published(self):
        fake_repo.calibrate(self.root, kind='bound')
        run = self._review(publish=False)
        # attest reads the run of this machine to write its record.
        key, _ = self._attest(run)
        # No judgment reads that run: the challenge is not calibrated until
        # the run is published with the record, as the pipelines and the
        # command attest do.
        self.assertIn(
            f'the record of its review run {run.run_id} cannot be '
            'read', seal.uncalibrated(self.root, _UNIT))
        fake_repo.publish_run(self.root, run.run_id)
        self.assertIsNone(seal.uncalibrated(self.root, _UNIT))
        self.assertIn(key, freeze.read_lock(self.root).attestations)

    def test_a_revoke_lasts_until_the_owner_attests_the_bytes_again(self):
        fake_repo.calibrate(self.root, kind='bound')
        first = self._review()
        key, _ = self._attest(first)
        with self.assertRaisesRegex(seal.SealError, 'calibration in force'):
            self._attest(first)
        with fake_repo.at(_LATER):
            revoke = seal.revoke(self.root, key, 'Its distinguish is weak.')
        self.assertEqual(revoke, f'{_UNIT}/revoke/20270101T000000Z')
        self.assertIn('no calibration', seal.uncalibrated(self.root, _UNIT))
        self.assertEqual(freeze.attested_files(self.root), {})
        # A new review of the same material, by an agent told nothing of
        # the revoke, does not undo it: neither the check of the pipelines
        # nor attest takes it.
        before = (self.root / 'sealed.lock').read_bytes()
        words = (f'the imports of {key}, which a revoke withdrew. A revoke '
                 'lasts')
        with self.assertRaisesRegex(seal.SealError, words):
            seal.check_attestable(self.root, seal.parse_unit(_UNIT),
                                  freeze.read_lock(self.root))
        with fake_repo.at(_LATEST):
            with self.assertRaisesRegex(seal.SealError, words):
                self._attest()
        self.assertEqual((self.root / 'sealed.lock').read_bytes(), before)
        self.assertIn('no calibration', seal.uncalibrated(self.root, _UNIT))
        # The owner records the same bytes again on purpose. One review
        # backs one record, even a withdrawn one.
        seal.check_attestable(self.root,
                              seal.parse_unit(_UNIT),
                              freeze.read_lock(self.root),
                              again=True)
        with fake_repo.at(_LATEST):
            with self.assertRaisesRegex(seal.SealError, 'one review backs'):
                self._attest(first, again=True)
            new, record = self._attest(again=True)
        self.assertNotEqual(new, key)
        self.assertEqual(
            attestations.revoked_twins(freeze.read_lock(self.root), record),
            [key])
        self.assertIsNone(seal.uncalibrated(self.root, _UNIT))
        self.assertEqual(self._levels(), [seal.AGENT, seal.AGENT])

    def test_other_material_is_attested_after_a_revoke(self):
        fake_repo.calibrate(self.root, kind='bound')
        key, _ = self._attest()
        with fake_repo.at(_LATER):
            seal.revoke(self.root, key, 'Its distinguish is weak.')
        (self.root /
         _STATEMENTS).write_text((self.root / _STATEMENTS).read_text() +
                                 '-- Clearer.\n')
        with fake_repo.at(_LATEST):
            new, record = self._attest()
        self.assertEqual(
            attestations.revoked_twins(freeze.read_lock(self.root), record), [])
        self.assertEqual(
            attestations.effective(self.root, freeze.read_lock(self.root),
                                   _UNIT, 'calibration',
                                   attestations.local_reader(self.root))[0],
            new)

    def test_a_challenge_that_never_had_a_calibration_says_so(self):
        self.assertEqual(
            seal.uncalibrated(self.root, _UNIT),
            f'{_UNIT} has no calibration: domains/toy/challenges/worst_ratio/'
            'calibration.json does not exist')

    def test_a_run_that_changes_the_review_of_a_record_is_voided(self):
        fake_repo.calibrate(self.root, kind='bound')
        key, _ = self._attest()
        review = challenges.calibration_review_file('toy', 'worst_ratio')
        # Protected while its record is in force, so that the gate sees a
        # change to it as a change to a protected file of its base.
        self.assertIn(review, freeze.attested_files(self.root))
        self.assertIn(review, freeze.protected_files(self.root))

        def rewrite(argv, cwd, env, stdin):
            del argv, env, stdin  # Unused.
            (cwd / review).chmod(0o644)
            (cwd / review).write_text('Second thoughts.\n\nVERDICT: APPROVE\n')
            return 0

        record = runner.run(self.root,
                            'prover',
                            fake_repo.BACKEND,
                            backends.Settings(),
                            run_record.RunOptions(task='Prove.'),
                            executor=rewrite,
                            environ={})
        self.assertEqual(record.status, run_record.VOIDED)
        self.assertIn(f'{review}: no longer protected',
                      record.frozen_violations)
        # The record no longer attests what is there: out of force, and the
        # challenge is not calibrated by it.
        lock = freeze.read_lock(self.root)
        self.assertFalse(
            freeze.record_in_force(self.root, lock, key,
                                   lock.attestations[key]))
        self.assertIn('no calibration', seal.uncalibrated(self.root, _UNIT))
        # It was made under the challenge's seal: check names it.
        self.assertEqual(freeze.check(self.root),
                         [f'{review}: MODIFIED (attested by {key})'])

    def test_a_reseal_after_its_material_changed_records_anew(self):
        fake_repo.calibrate(self.root, kind='bound')
        old, _ = self._attest()
        self.assertEqual(seal.unseal(self.root, _UNIT),
                         [f'toy:{claim}' for claim in _CLAIMS])
        (self.root /
         _STATEMENTS).write_text((self.root / _STATEMENTS).read_text() +
                                 '-- Clearer.\n')
        with fake_repo.at(_LATER):
            self._seal(_UNIT)
        lock = freeze.read_lock(self.root)
        self.assertFalse(
            freeze.record_in_force(self.root, lock, old,
                                   lock.attestations[old]))
        [new] = set(lock.attestations) - {old}
        self.assertEqual(lock.attestations[new]['origin'], 'seal')
        self.assertEqual(
            attestations.effective(self.root, lock, _UNIT, 'calibration',
                                   attestations.local_reader(self.root))[0],
            new)
        self.assertEqual(freeze.check(self.root), [])
        self.assertIsNone(seal.uncalibrated(self.root, _UNIT))
        self.assertEqual(self._levels(), [seal.AGENT, seal.AGENT])

    def test_revoke_refuses_what_it_cannot_withdraw(self):
        fake_repo.calibrate(self.root, kind='bound')
        key, _ = self._attest()
        with self.assertRaisesRegex(seal.SealError, 'no record'):
            seal.revoke(self.root, f'{_UNIT}/calibration/20200101T000000Z',
                        'Gone.')
        with self.assertRaisesRegex(seal.SealError, 'reason'):
            seal.revoke(self.root, key, ' ')
        with fake_repo.at(_LATER):
            revoke = seal.revoke(self.root, key, 'Wrong.')
        for name, words in ((key, 'revoked already'), (revoke, 'is a revoke')):
            with self.subTest(name=name):
                with self.assertRaisesRegex(seal.SealError, words):
                    seal.revoke(self.root, name, 'Again.')


class AttestRefusalTest(AttestTestCase):
    """What ``attest`` refuses; it writes nothing then."""

    def setUp(self):
        super().setUp()
        fake_repo.calibrate(self.root, kind='bound')
        self.before = (self.root / 'sealed.lock').read_bytes()

    def _refused(self, words: str, **kwargs) -> None:
        with self.assertRaisesRegex(seal.SealError, words):
            self._attest(**kwargs)
        self.assertEqual((self.root / 'sealed.lock').read_bytes(), self.before)

    def test_a_unit_that_is_not_a_sealed_challenge(self):
        with self.assertRaisesRegex(seal.SealError, 'not a challenge'):
            seal.attest(self.root, 'toy', 'run')
        run = self._review()
        seal.unseal(self.root, _UNIT)
        self.before = (self.root / 'sealed.lock').read_bytes()
        self._refused('level "draft"', record=run)

    def test_a_frozen_challenge(self):
        run = self._review()
        with (self.root / 'FROZEN').open('a') as frozen:
            frozen.write('domains/toy/domain.json\n'
                         f'{_LEAN}/Setup.lean\n{_LEAN}/Statements.lean\n'
                         'domains/toy/challenges/worst_ratio.json\n'
                         f'{_LEAN}/Challenges/WorstRatio.lean\n')
        freeze.lock(self.root)
        self.assertEqual(seal.level(self.root, _UNIT), seal.HUMAN)
        self._refused('level "human"', record=run)

    def test_a_stale_challenge(self):
        run = self._review()
        seal.unseal(self.root, 'toy')
        self.before = (self.root / 'sealed.lock').read_bytes()
        self._refused('stale: toy, which it imports, is not sealed', record=run)

    def test_a_seal_that_records_no_imports(self):
        # As seals were before the records of evidence: the lock no longer
        # reads.
        run = self._review()
        lock = freeze.read_lock(self.root)
        del lock.units[_UNIT]['imports']
        freeze.write_lock(self.root, lock)
        self.before = (self.root / 'sealed.lock').read_bytes()
        self._refused('the "imports" of toy@worst_ratio are not', record=run)

    def test_a_review_of_the_content(self):
        # Its file is the seal's, which is protected: the run writes none.
        run = fake_repo.review(self.root, _UNIT, verdict='')
        self.assertTrue(run.ok)
        self._refused('reviewed the content of', record=run)

    def test_a_review_of_other_bytes(self):
        run = self._review()
        (self.root /
         _STATEMENTS).write_text((self.root / _STATEMENTS).read_text() +
                                 '-- changed\n')
        self._refused('changed since review run', record=run)

    def test_a_review_that_does_not_approve(self):
        self._refused('does not end with',
                      record=self._review(verdict='REVISE'))

    def test_a_review_started_inside_another_run(self):
        run = self._review()
        path = self.root / 'runs' / run.run_id / 'run.json'
        path.write_text(
            json.dumps({
                **json.loads(path.read_text()), 'parent_run': 'modeler-run'
            }))
        self._refused('was started inside the run modeler-run', record=run)

    def test_a_review_file_changed_after_the_run(self):
        run = self._review()
        review = self.root / challenges.calibration_review_file(
            'toy', 'worst_ratio')
        review.write_text('Other.\n\nVERDICT: APPROVE\n')
        self._refused('not the review that', record=run)

    def test_a_calibration_that_lacks_a_kind(self):
        name = self.root / challenges.calibration_json('toy', 'worst_ratio')
        raw = json.loads(name.read_text())
        raw['targets'] = raw['targets'][:1]
        name.write_text(json.dumps(raw))
        self._refused('no "distinguish" target')

    def test_a_calibration_that_is_not_proved_or_does_not_build(self):
        run = self._review()

        @fake_lean.one_by_one
        def unproved(command, cwd):
            if list(command[:2]) != [
                    'lake', 'build'
            ] and ('notTheMisreading' in fake_repo.checked_theorem(command)):
                return 0, fake_repo.checked_output('sorryAx', command=command)
            return fake_repo.lean_from_proved_file(command, cwd)

        self._refused('does not prove its calibration',
                      record=run,
                      runner=unproved)
        self._refused('lake build',
                      record=run,
                      runner=lambda command, cwd: (1, 'error'))

    def test_a_key_that_is_taken(self):
        with fake_repo.at(_LATER):
            key, _ = self._attest()
            seal.revoke(self.root, key, 'Wrong.')
            self.before = (self.root / 'sealed.lock').read_bytes()
            self._refused('is taken', again=True)

    def test_the_bytes_of_a_revoked_record(self):
        with fake_repo.at(_LATER):
            key, _ = self._attest()
            seal.revoke(self.root, key, 'Wrong.')
        self.before = (self.root / 'sealed.lock').read_bytes()
        with fake_repo.at(_LATEST):
            self._refused(f'{key}, which a revoke withdrew. A revoke lasts')

    def test_a_review_of_a_calibration_needs_its_material(self):
        (self.root / _STATEMENTS).unlink()
        with self.assertRaisesRegex(run_record.RunRefusedError,
                                    'a review of its calibration needs'):
            self._review()

    def test_a_calibration_that_imports_a_draft(self):
        # A draft's files are protected by nothing: an edit of one would
        # put the record out of force with no revoke.
        fake_repo.write_domain(self.root, name='other')
        statements = self.root / _STATEMENTS
        statements.write_text('module\n\npublic import '
                              f'LoopGT.Domains.Other.Setup\n\n'
                              f'{statements.read_text()}')
        words = 'its calibration imports other, which is not sealed or frozen'
        with self.assertRaisesRegex(seal.SealError, words):
            seal.material_imports(self.root, seal.parse_unit(_UNIT))
        with self.assertRaisesRegex(run_record.RunRefusedError, words):
            self._review()
        # Nor does a review from before the import make a record.
        statements.write_text(statements.read_text().replace(
            'public import LoopGT.Domains.Other.Setup\n', ''))
        run = self._review()
        statements.write_text('module\n\npublic import '
                              f'LoopGT.Domains.Other.Setup\n\n'
                              f'{statements.read_text()}')
        self._refused(words, record=run)
        # Once the draft is sealed, the calibration may rest on it.
        self._seal('other')
        self.assertIn('lean/LoopGT/Domains/Other/Setup.lean',
                      seal.material_imports(self.root, seal.parse_unit(_UNIT)))


if __name__ == '__main__':
    unittest.main()
