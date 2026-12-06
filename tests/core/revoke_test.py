"""Tests for a revoke that lasts: the bytes that neither seal nor attest
records again, and the seals that a revoked record backs no more."""

import unittest

from loopgt.core import attestations
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.records import scaffold
from tests import fake_repo

_UNIT = 'toy@worst_ratio'
_STATEMENTS = ('lean/LoopGT/Domains/Toy/Challenges/WorstRatio/'
               'Calibration.lean')
_SOLUTION = 'toy:worst_ratio_lower_17_over_12'
_THEOREM = 'LoopGT.Toy.WorstRatioLower17Over12.solution'
_LATER = '2027-01-01T00:00:00+00:00'
_LATEST = '2027-01-02T00:00:00+00:00'


def _seal(root, unit: str, **kwargs) -> dict:
    """Seals a unit after a review of its content."""
    return seal.seal(root,
                     unit,
                     fake_repo.review(root, unit).run_id,
                     runner=fake_repo.lean_from_proved_file,
                     **kwargs)


def _attest_again(root) -> str:
    """Records the calibration as it is, after a review of it alone, as the
    owner's ``attest --again`` does; returns the record's key."""
    run = fake_repo.review(root, _UNIT, review_kind='calibration')
    key, _ = seal.attest(root,
                         _UNIT,
                         run.run_id,
                         runner=fake_repo.lean_from_proved_file,
                         again=True)
    return key


class ResealTest(fake_repo.TestCase):
    """A challenge whose calibration the owner revoked, unsealed and sealed
    again."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        _seal(self.root, 'toy')
        fake_repo.write_challenge(self.root)
        _seal(self.root, _UNIT)
        [self.key] = freeze.read_lock(self.root).attestations
        seal.revoke(self.root, self.key, 'A target is too weak.')
        seal.unseal(self.root, _UNIT)

    def test_a_reseal_records_no_revoked_bytes_again(self):
        # A new review of the same content and material does not undo the
        # revoke, whatever reviewed it.
        before = (self.root / freeze.SEAL_NAME).read_bytes()
        with fake_repo.at(_LATER):
            with self.assertRaisesRegex(
                    seal.SealError, f'the imports of {self.key}, which a '
                    'revoke withdrew. A revoke lasts: change the material'):
                _seal(self.root, _UNIT)
        self.assertEqual((self.root / freeze.SEAL_NAME).read_bytes(), before)
        # The owner seals the content alone, and records the same bytes
        # again on purpose.
        with fake_repo.at(_LATER):
            _seal(self.root, _UNIT, skip_build=True)
        self.assertIn('no calibration', seal.uncalibrated(self.root, _UNIT))
        with fake_repo.at(_LATEST):
            _attest_again(self.root)
        self.assertIsNone(seal.uncalibrated(self.root, _UNIT))

    def test_a_reseal_records_other_material(self):
        statements = self.root / _STATEMENTS
        statements.write_text(statements.read_text() + '-- Stronger.\n')
        with fake_repo.at(_LATER):
            _seal(self.root, _UNIT)
        self.assertIsNone(seal.uncalibrated(self.root, _UNIT))


class SolutionTest(fake_repo.TestCase):
    """A solution that relied on a calibration that the owner revoked."""

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        (self.root / fake_repo.PROVED_FILE).write_text(f'{_THEOREM}\n')

    def _seal(self) -> dict:
        return seal.seal_derived(self.root,
                                 _SOLUTION,
                                 runner=fake_repo.lean_from_proved_file)

    def test_a_revoked_calibration_stays_withdrawn_for_its_solutions(self):
        # The owner records the same bytes again: the solution that relied
        # on the revoked record counts once it is sealed again.
        [key] = self._seal()['relies_on']
        seal.revoke(self.root, key, 'A target does not test what it says.')
        with fake_repo.at(_LATER):
            new = _attest_again(self.root)
        self.assertIsNone(seal.uncalibrated(self.root, _UNIT))
        lock = freeze.read_lock(self.root)
        reader = attestations.repository_reader(self.root, _UNIT)
        self.assertIsNone(
            attestations.effective_for(self.root, lock, key, reader))
        self.assertEqual(seal.stale(self.root, _SOLUTION),
                         [f'{key}, which it relies on, is no longer effective'])
        self.assertEqual(
            seal.result_level(self.root, 'toy', 'worst_ratio_lower_17_over_12'),
            seal.DRAFT)
        seal.unseal(self.root, _SOLUTION)
        self.assertEqual(self._seal()['relies_on'], [new])
        self.assertEqual(seal.stale(self.root, _SOLUTION), [])


if __name__ == '__main__':
    unittest.main()
