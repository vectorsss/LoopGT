"""Tests for ci.gate.lock_rules: what each part of a pull request does to
sealed.lock.

Each test plays one threat: weakening a calibration after it is attested, an
old writer that drops the records, a revoke in a pipeline's stage, a stage
that appends what its pipeline does not write, and a stage that protects
what it does not name.
"""

import contextlib
import io
import json
import unittest
from unittest import mock

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import freeze
from loopgt.core import seal
from ci.gate import lock_rules
from ci.gate import maintainers
from ci.gate import protected
from ci.gate import review_gate
from ci.gate import stages
from tests import fake_repo
from tests.ci import lock_fixture

_UNIT = lock_fixture.UNIT
_LISTED = challenges.calibration_json('toy', 'worst_ratio')
_LATER = '2027-01-01T00:00:00+00:00'


def _rules(strict: bool = False) -> maintainers.Rules:
    return maintainers.Rules(strict, 'a test', 'paper/toy-1201-0000', 'owner')


class _RulesCase(lock_fixture.AttestCase):
    """The rules on segments of a pull request, made by hand."""

    def _segment(self,
                 kind: str,
                 *units: str,
                 strict: bool = False) -> stages.Segment:
        """Commits what changed and returns the segment from the base."""
        lock_fixture.publish_runs(self.root)
        return stages.Segment(self.base, self._commit(), _rules(strict), kind,
                              units)

    def _found(self, kind: str, *units: str, strict: bool = False) -> list[str]:
        """The problems of the lock rules and of the shape of a segment."""
        segment = self._segment(kind, *units, strict=strict)
        return (lock_rules.problems(self.root, segment) +
                stages.shape_problems(self.root, segment))


class AttestedTest(_RulesCase):
    """A calibration that the owner attested after the seal."""

    def test_the_owner_s_own_stage_that_attests_passes(self):
        self._attest()
        self.assertEqual(self._found(stages.MANUAL), [])
        # It newly protects the material and the review of its record.
        review = challenges.calibration_review_file('toy', 'worst_ratio')
        newly = (lock_rules.snapshot(self.root, 'HEAD').protected -
                 lock_rules.snapshot(self.root, self.base).protected)
        self.assertIn(review, newly)
        self.assertIn(_LISTED, newly)

    def test_no_pipeline_s_stage_attests(self):
        self._attest()
        found = self._found(stages.CHALLENGE, _UNIT)
        self.assertTrue(
            any('a stage of a challenge appends only the record of origin '
                f'seal that the new seal of {_UNIT} writes with it' in problem
                for problem in found), found)

    def test_weakening_a_calibration_after_it_is_attested_fails(self):
        key, _ = self._attest()
        self.base = self._commit('Attest')
        listed = json.loads((self.root / _LISTED).read_text())
        listed['targets'] = listed['targets'][1:]
        (self.root / _LISTED).write_text(json.dumps(listed))
        # In a pipeline's stage, under the strict rules, and in any stage's
        # tree, which freeze check reads.
        found = self._found(stages.CHALLENGE, _UNIT)
        self.assertTrue(
            any(f'changes {_LISTED}, which is protected at its base' in problem
                for problem in found), found)
        self.assertEqual(
            protected.changed_protected(self.root, self.base, 'HEAD'),
            [_LISTED])
        self.assertIn(f'freeze check: {_LISTED}: MODIFIED (attested by {key})',
                      review_gate._freeze_problems(self.root))  # pylint: disable=protected-access


class ChallengeStageTest(lock_fixture.GateCase):
    """A stage of kind challenge appends at most the record of its seal."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        self._seal('toy')
        fake_repo.write_question(self.root)
        self._start()
        fake_repo.write_challenge(self.root)
        self._seal(_UNIT)
        self._keep('Seal the challenge')

    def _found(self) -> list[str]:
        lock_fixture.publish_runs(self.root)
        segment = stages.Segment(self.base, self._commit(), _rules(),
                                 stages.CHALLENGE, (_UNIT,))
        return (lock_rules.problems(self.root, segment) +
                stages.shape_problems(self.root, segment))

    def test_the_seal_and_its_record_pass(self):
        self.assertEqual(len(self._lock().attestations), 1)
        self.assertEqual(self._found(), [])

    def test_no_other_record(self):
        found = self._lock()
        (key, record), = found.attestations.items()
        later = {**record, 'recorded_at': _LATER}
        for name, units, records, words in (
            ('two records', found.units, {
                key: record,
                attestations.key_of(later): later
            }, 'appends 2 records'),
            ('another run', found.units, {
                key: {
                    **record, 'review': {
                        **record['review'], 'run_id': 'other'
                    }
                }
            }, f'appends the record {key}'),
            ('another origin', found.units, {
                key: {
                    **record, 'origin': attestations.ATTEST
                }
            }, f'appends the record {key}'),
            ('no seal', {
                name: entry
                for name, entry in found.units.items()
                if name != _UNIT
            }, found.attestations, f'appends the record {key}'),
        ):
            with self.subTest(name=name):
                self._write(freeze.Lock(found.schema, units, records))
                problems = self._found()
                self.assertTrue(any(words in problem for problem in problems),
                                problems)
                self._back()


class ResealTest(_RulesCase):
    """A challenge sealed again on the content of its attested calibration."""

    def test_its_calibration_is_in_force_again_and_no_record_is_new(self):
        self._attest()
        seal.unseal(self.root, _UNIT)
        self.base = self._commit('Attest, then unseal')
        with fake_repo.at(_LATER):
            self._seal(_UNIT)
        self.assertEqual(len(self._lock().attestations), 1)
        self.assertIsNone(seal.uncalibrated(self.root, _UNIT))
        self.assertEqual(self._found(stages.CHALLENGE, _UNIT), [])

    def test_the_record_it_rests_on_stays_protected_and_checked(self):
        key, _ = self._attest()
        seal.unseal(self.root, _UNIT)
        with fake_repo.at(_LATER):
            self._seal(_UNIT)
        lock_fixture.publish_runs(self.root)
        self.base = self._commit('Attest, unseal, seal again')
        self.assertEqual(
            [name for name, _ in freeze.current_records(self._lock())], [key])
        review = challenges.calibration_review_file('toy', 'worst_ratio')
        (self.root / review).write_text('Changed.\n\nVERDICT: REJECT\n')
        self._commit('Change the review of the calibration')
        self.assertEqual(
            protected.changed_protected(self.root, self.base, 'HEAD'), [review])
        self.assertIn(f'freeze check: {review}: MODIFIED (attested by {key})',
                      review_gate._freeze_problems(self.root))  # pylint: disable=protected-access


class OtherStagesTest(_RulesCase):
    """Other pipelines' stages append no record, and a revoke is the
    owner's."""

    def test_no_other_pipeline_appends_a_record(self):
        self._attest()
        for kind, units in ((stages.SEAL, (lock_fixture.CLAIM,)),
                            (stages.INDEX, ()), (stages.SETUP, ('toy',))):
            with self.subTest(kind=kind):
                segment = self._segment(kind, *units)
                found = lock_rules.problems(self.root, segment)
                self.assertTrue(
                    any(f'a stage of kind "{kind}" appends no record' in problem
                        for problem in found), found)
                fake_repo.git(self.root, 'reset', '-q', '--soft', 'HEAD~1')

    def test_a_revoke_is_the_owners_own(self):
        key, _ = self._attest()
        self.base = self._commit('Attest')
        with fake_repo.at(_LATER):
            revoke = seal.revoke(self.root, key, 'A target is too weak.')
        for kind, strict, refused in (
            (stages.MANUAL, False, False),
            ('', False, False),
            ('', True, True),
            (stages.UNMARKED, True, True),
            (stages.CHALLENGE, False, True),
            (stages.SEAL, False, True),
            (stages.INDEX, False, True),
        ):
            with self.subTest(kind=kind, strict=strict):
                units = (_UNIT,) if kind == stages.CHALLENGE else ()
                segment = self._segment(kind, *units, strict=strict)
                found = lock_rules.problems(self.root, segment)
                self.assertEqual(
                    any(f'appends the revoke record {revoke}' in problem
                        for problem in found), refused, found)
                fake_repo.git(self.root, 'reset', '-q', '--soft', 'HEAD~1')


class AgainTest(_RulesCase):
    """A revoke lasts: a record of the same bytes as a revoked one is the
    owner's own, as a revoke is."""

    def _revoked(self) -> str:
        """Attests, revokes the record and makes that the base; returns
        the key of the revoked record."""
        key, _ = self._attest()
        with fake_repo.at(_LATER):
            seal.revoke(self.root, key, 'A target is too weak.')
        lock_fixture.publish_runs(self.root)
        self.base = self._commit('Attest, then revoke')
        return key

    def _again(self, **kwargs) -> str:
        run = fake_repo.review(self.root, _UNIT, review_kind='calibration')
        with fake_repo.at('2027-01-02T00:00:00+00:00'):
            key, _ = seal.attest(self.root,
                                 _UNIT,
                                 run.run_id,
                                 runner=fake_repo.lean_from_proved_file,
                                 **kwargs)
        return key

    def test_only_the_owner_records_revoked_bytes_again(self):
        revoked = self._revoked()
        again = self._again(again=True)
        words = (f'appends the record {again}, which attests the content, '
                 f'the material and the imports of {revoked}, which a revoke '
                 'withdrew: a revoke lasts')
        for kind, strict, refused in (
            (stages.MANUAL, False, False),
            ('', False, False),
            ('', True, True),
            (stages.UNMARKED, True, True),
            (stages.CHALLENGE, False, True),
        ):
            with self.subTest(kind=kind, strict=strict):
                units = (_UNIT,) if kind == stages.CHALLENGE else ()
                segment = self._segment(kind, *units, strict=strict)
                found = lock_rules.problems(self.root, segment)
                self.assertEqual(any(words in problem for problem in found),
                                 refused, found)
                fake_repo.git(self.root, 'reset', '-q', '--soft', 'HEAD~1')

    def test_a_record_of_other_bytes_is_no_concern(self):
        self._revoked()
        statements = (self.root / f'{lock_fixture.LEAN}/Challenges/'
                      'WorstRatio/Calibration.lean')
        statements.write_text(statements.read_text() + '-- Stronger.\n')
        self._again()
        self.assertEqual(self._found(stages.MANUAL), [])


class KeptTest(_RulesCase):
    """Records at the base stay, and the schema does not decrease."""

    def test_an_old_writer_that_drops_the_records_fails(self):
        key, _ = self._attest()
        self.base = self._commit('Attest')
        units = self._lock().units
        # As a tool written before the records would write the lock: in
        # schema 1, which no longer reads.
        (self.root / freeze.SEAL_NAME).write_text(
            json.dumps({'units': units}, indent=2, sort_keys=True) + '\n')
        for kind in (stages.MANUAL, '', stages.SEAL):
            with self.subTest(kind=kind):
                found = lock_rules.problems(self.root, self._segment(kind))
                self.assertTrue(
                    any('sealed.lock is unreadable' in problem
                        for problem in found), found)
                fake_repo.git(self.root, 'reset', '-q', '--soft', 'HEAD~1')
        # Or in schema 2 without them.
        freeze.write_lock(self.root, freeze.Lock(2, units, {}))
        found = lock_rules.problems(self.root, self._segment(stages.MANUAL))
        self.assertTrue(
            any(f'changes or removes the record {key}' in problem
                for problem in found), found)

    def test_a_changed_record_fails(self):
        key, record = self._attest()
        self.base = self._commit('Attest')
        self._replace(key, {
            **record, 'audit': {
                **record['audit'], 'proved': {}
            }
        })
        found = lock_rules.problems(self.root, self._segment(stages.MANUAL))
        self.assertEqual(found, [
            f'the stage "manual" changes or removes the record {key} of '
            'sealed.lock: records are only appended, and a revoke record '
            'withdraws one'
        ])

    def test_a_lock_that_does_not_read_fails(self):
        (self.root / freeze.SEAL_NAME).write_text(
            '{"attestations": {}, "schema": 2, "units": {"toy": {}}}\n')
        found = lock_rules.problems(self.root, self._segment(stages.MANUAL))
        self.assertEqual(len(found), 1, found)
        self.assertIn('sealed.lock is unreadable: the "files" of toy', found[0])

    def test_a_segment_that_leaves_the_lock_has_nothing_to_check(self):
        (self.root / 'notes.txt').write_text('A note.\n')
        self.assertEqual(
            lock_rules.problems(self.root,
                                self._segment(stages.RESEARCH, strict=True)),
            [])


class ReadingTest(unittest.TestCase):
    """The gate reads a lock as the core reads it, with its functions."""

    def test_a_review_that_names_no_path_from_the_root_is_unreadable(self):
        for file in ('/abs/review.md', 'a//b.md',
                     'domains/toy/../../etc/passwd', 'a\\b.md', 5, None):
            text = json.dumps({
                'attestations': {},
                'schema': 2,
                'units': {
                    'toy': {
                        'files': {
                            'x': 'a' * 64
                        },
                        'imports': {},
                        'review': {
                            'file': file,
                            'sha256': 'b' * 64
                        }
                    }
                }
            })
            with self.subTest(file=file):
                with self.assertRaisesRegex(lock_rules.LockError,
                                            'names no file and digest'):
                    lock_rules.parse(text)
                with self.assertRaisesRegex(ValueError,
                                            'names no file and digest'):
                    freeze.reviews(freeze.parse_lock(text))


class WithdrawalTest(_RulesCase):
    """A record in force stays in force, unless the owner revokes it."""

    _OTHER = 'lean/LoopGT/Domains/Other/Setup.lean'

    def setUp(self):
        super().setUp()
        # The calibration rests on the Setup of another pack, sealed when
        # it was attested and unsealed by the owner since: its files are
        # protected by nothing now.
        fake_repo.write_domain(self.root, name='other')
        self._seal('other')
        fake_repo.calibrate(self.root, kind='bound')
        statements = (self.root / lock_fixture.LEAN /
                      'Challenges/WorstRatio/Calibration.lean')
        statements.write_text('module\n\npublic import '
                              'LoopGT.Domains.Other.Setup\n\n'
                              f'{statements.read_text()}')
        run = fake_repo.review(self.root, _UNIT, review_kind='calibration')
        self.key, record = seal.attest(self.root,
                                       _UNIT,
                                       run.run_id,
                                       runner=fake_repo.lean_from_proved_file)
        self.assertIn(self._OTHER, record['imports'])
        seal.unseal(self.root, 'other')
        lock_fixture.publish_runs(self.root)
        self.base = self._commit('Attest, then unseal what it rests on')
        self.assertIn(self.key, lock_rules.snapshot(self.root, 'HEAD').in_force)

    def test_an_edit_of_what_a_record_rests_on_withdraws_it(self):
        (self.root / self._OTHER).write_text('def setup := 2\n')
        for kind, strict, refused in (
            ('', True, True),
            (stages.RESEARCH, True, True),
            (stages.SETUP, False, True),
            (stages.MANUAL, False, False),
            ('', False, False),
        ):
            with self.subTest(kind=kind, strict=strict):
                units = ('other',) if kind == stages.SETUP else ()
                segment = self._segment(kind, *units, strict=strict)
                # Nothing protects the file: the check of protected paths
                # does not see it.
                self.assertEqual(
                    protected.changed_protected(self.root, self.base, 'HEAD'),
                    [])
                found = lock_rules.problems(self.root, segment)
                self.assertEqual(
                    any(f'puts the record {self.key}, which is in force at '
                        f'its base, out of force without a revoke: it changes '
                        f'{self._OTHER}, which the record rests on' in problem
                        for problem in found), refused, found)
                fake_repo.git(self.root, 'reset', '-q', '--soft', 'HEAD~1')

    def test_a_revoke_of_the_owner_withdraws_it(self):
        with fake_repo.at(_LATER):
            seal.revoke(self.root, self.key, 'It rests on a draft.')
        (self.root / self._OTHER).write_text('def setup := 2\n')
        self.assertEqual(
            lock_rules.problems(self.root, self._segment(stages.MANUAL)), [])

    def test_a_segment_that_touches_nothing_a_record_rests_on(self):
        (self.root / 'notes.txt').write_text('A note.\n')
        segment = self._segment(stages.RESEARCH, strict=True)
        # No tree is read: no file that decides a record's force changed.
        with mock.patch.object(lock_rules,
                               'snapshot',
                               side_effect=AssertionError('read a tree')):
            self.assertEqual(lock_rules.problems(self.root, segment), [])


class ProtectionTest(_RulesCase):
    """A pipeline's stage protects only the files of what it names."""

    def test_a_stage_that_protects_another_file_fails(self):
        with (self.root / freeze.LIST_NAME).open('a') as frozen:
            frozen.write('domains/toy/paper_runs/\n')
        freeze.lock(self.root)
        self.base = self._commit('Freeze the records of papers')
        (self.root / 'domains/toy/paper_runs').mkdir()
        (self.root /
         'domains/toy/paper_runs/toy-1201-0000.json').write_text('{}\n')
        found = self._found(stages.INDEX)
        self.assertEqual(found, [
            'the stage "index" protects domains/toy/paper_runs/'
            'toy-1201-0000.json, which is no file of a unit that its line '
            'names, of the review of its seal, or of a record that the stage '
            'appends or that is about such a unit and in force again, its '
            'material or its review'
        ])

    def test_the_snapshot_is_what_the_core_protects(self):
        self._attest()
        self._commit('Attest')
        snapshot = lock_rules.snapshot(self.root, 'HEAD')
        self.assertEqual(snapshot.protected,
                         frozenset(freeze.protected_files(self.root)))
        self.assertEqual(snapshot.attested,
                         frozenset(freeze.attested_files(self.root)))
        self.assertIn(_LISTED, snapshot.protected)
        self.assertIn('domains/toy/challenges/worst_ratio_review_agent.md',
                      snapshot.protected)


class ProtectedPathsTest(_RulesCase):
    """The files that sealed.lock protects, for every author."""

    def test_review_and_attested_files_are_protected(self):
        self._attest()
        self.base = self._commit('Attest')
        review = 'domains/toy/challenges/worst_ratio_review_agent.md'
        statements = (f'{lock_fixture.LEAN}/Challenges/WorstRatio/'
                      'Calibration.lean')
        for path in (review, _LISTED, statements):
            (self.root / path).write_text('Changed.\n')
        (self.root / 'notes.txt').write_text('A note.\n')
        self._commit()
        self.assertEqual(
            protected.changed_protected(self.root, self.base, 'HEAD'),
            sorted((review, _LISTED, statements)))

    def test_a_record_out_of_force_protects_nothing(self):
        key, _ = self._attest()
        with fake_repo.at(_LATER):
            seal.revoke(self.root, key, 'A target is too weak.')
        self.base = self._commit('Attest and revoke')
        (self.root / _LISTED).write_text('{}\n')
        self._commit()
        self.assertEqual(
            protected.changed_protected(self.root, self.base, 'HEAD'), [])

    def test_the_command_fails_on_a_lock_that_does_not_read(self):
        (self.root / freeze.SEAL_NAME).write_text('{"units": []}\n')
        self._commit()
        output = io.StringIO()
        with contextlib.redirect_stdout(output), mock.patch.object(
                maintainers, 'load', return_value=frozenset({'owner'})):
            code = protected.main([
                '--root',
                str(self.root), 'changed', '--base', self.base, '--head',
                'HEAD', '--branch', 'fix', '--author', 'owner'
            ])
        self.assertEqual(code, 1, output.getvalue())
        self.assertIn('FAIL: the protected paths cannot be read',
                      output.getvalue())


if __name__ == '__main__':
    unittest.main()
