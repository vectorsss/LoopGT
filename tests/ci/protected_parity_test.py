"""The gate protects what the core protects.

``ci.gate.protected`` reads what ``sealed.lock`` protects at a revision, and
the core reads it in a tree (``freeze.protected_files``). The hook copies the
core's rule too, and its test compares the two on these states of a
repository (``tests/agents/guard_frozen_test.py``); this test compares the
gate with the core on the same states, so that no copy drifts from the rule.
"""

import hashlib
import json
import unittest

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import freeze
from loopgt.core import seal
from ci.gate import protected
from tests import fake_repo

_UNIT = 'toy@worst_ratio'
# The digest of the files that the records below attest.
_DIGEST = hashlib.sha256(b'{}').hexdigest()
_LATER = '2027-01-01T00:00:00+00:00'
_LATEST = '2027-01-02T00:00:00+00:00'


class ParityTest(fake_repo.TestCase):
    """The protected paths of the gate and of the core, state by state."""

    def setUp(self):
        super().setUp()
        self.root = self.root.resolve()
        fake_repo.write_solvable(self.root)
        fake_repo.init_git(self.root)
        self.materials = [
            challenges.calibration_json('toy', 'worst_ratio'),
            'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration.lean'
        ]
        self.review = challenges.calibration_review_file('toy', 'worst_ratio')

    def _key(self) -> str:
        found = attestations.records(freeze.read_lock(self.root), _UNIT,
                                     'calibration')
        return found[-1][0]

    def _attest(self) -> str:
        """Withdraws the calibration of the seal and attests a new one of
        the same bytes, as only the owner's ``attest --again`` does."""
        with fake_repo.at(_LATER):
            seal.revoke(self.root, self._key(), 'Attested again.')
        run = fake_repo.review(self.root, _UNIT, review_kind='calibration')
        with fake_repo.at(_LATEST):
            key, _ = seal.attest(self.root,
                                 _UNIT,
                                 run.run_id,
                                 runner=fake_repo.lean_from_proved_file,
                                 again=True)
        return key

    def _assert_parity(self) -> set[str]:
        """Commits the tree and compares the gate with the core on every
        path of the tree and every path that the lock names, each asked
        alone, as a pull request that changes that path alone asks it.

        Returns:
            What the core protects.
        """
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '--allow-empty', '-m', 'State')
        core = set(freeze.protected_files(self.root))
        found = freeze.read_lock(self.root)
        candidates = set(fake_repo.git(self.root,
                                       'ls-files').splitlines()) | core
        for record in found.attestations.values():
            candidates |= set(freeze.record_files(record))
        candidates -= {
            path for path in candidates
            if protected.is_protected(path, (), set())
        }
        gate = {
            path for path in candidates
            if protected.protected_at(self.root, 'HEAD', path)
        }
        self.assertEqual(gate, core & candidates)
        self.assertEqual(
            protected.protected_paths(self.root, 'HEAD', candidates), gate)
        return core

    def test_a_calibration_of_the_seal(self):
        core = self._assert_parity()
        self.assertLessEqual(set(self.materials), core)

    def test_an_attested_calibration_and_its_review(self):
        self._attest()
        core = self._assert_parity()
        self.assertLessEqual({self.review, *self.materials}, core)

    def test_a_revoked_record(self):
        with fake_repo.at(_LATER):
            seal.revoke(self.root, self._key(), 'A target is too weak.')
        core = self._assert_parity()
        self.assertTrue(core.isdisjoint(self.materials))

    def test_a_record_about_other_content(self):
        seal.unseal(self.root, _UNIT)
        self.assertTrue(self._assert_parity().isdisjoint(self.materials))

    def test_a_record_whose_material_or_review_was_edited(self):
        key = self._attest()
        self.assertIn(self.review, self._assert_parity())
        (self.root / self.review).write_text('Edited.\n\nVERDICT: APPROVE\n')
        self.assertNotIn(self.review, self._assert_parity())
        self.assertEqual(freeze.check(self.root),
                         [f'{self.review}: MODIFIED (attested by {key})'])

    def test_a_record_that_a_reseal_adopted(self):
        key = self._attest()
        seal.unseal(self.root, _UNIT)
        with fake_repo.at('2027-02-01T00:00:00+00:00'):
            seal.seal(self.root,
                      _UNIT,
                      fake_repo.review(self.root, _UNIT).run_id,
                      runner=fake_repo.lean_from_proved_file)
        # The seal wrote no second record: it rests on the attested one.
        self.assertEqual(self._key(), key)
        self.assertLessEqual({self.review, *self.materials},
                             self._assert_parity())

    def test_records_that_read(self):
        found = freeze.read_lock(self.root)
        record = found.attestations[self._key()]
        others = {
            # Out of force: a file it imports changed.
            'a': {
                **record, 'imports': {
                    'domains/toy/domain.json': '0' * 64
                },
                'files': {
                    'imported.txt': _DIGEST
                }
            },
            # In force through a frozen file, without a seal.
            'b': {
                **record, 'unit': 'toy@other',
                'content': {
                    'verifier.py': freeze.digest(self.root / 'verifier.py')
                },
                'files': {
                    'frozen.txt': _DIGEST
                },
                'review': {
                    **record['review'], 'file': 'frozen_review.md',
                    'sha256': _DIGEST
                }
            },
            # A revoke protects nothing, and withdraws what it names.
            'f': {
                'kind': 'revoke',
                'unit': _UNIT,
                'revokes': 'g',
                'reason': 'A test.',
                'recorded_at': record['recorded_at']
            },
            'g': {
                **record, 'files': {
                    'revoked.txt': _DIGEST
                }
            },
        }
        for name in ('frozen.txt', 'frozen_review.md', 'imported.txt',
                     'revoked.txt'):
            (self.root / name).write_text(json.dumps({}))
        freeze.write_lock(
            self.root,
            freeze.Lock(2, found.units, {
                **found.attestations,
                **others
            }))
        core = self._assert_parity()
        self.assertLessEqual({'frozen.txt', 'frozen_review.md'}, core)
        self.assertTrue(core.isdisjoint({'imported.txt', 'revoked.txt'}))


if __name__ == '__main__':
    unittest.main()
