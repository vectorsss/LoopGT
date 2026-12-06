"""Tests for loopgt.core.attestations: records, force and validity."""

import copy
import datetime
import json
import unittest

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import freeze
from loopgt.core import migration
from loopgt.core import seal
from tests import fake_repo

_UNIT = 'toy@worst_ratio'
_LEAN = 'lean/LoopGT/Domains/Toy'
_STATEMENTS = f'{_LEAN}/Challenges/WorstRatio/Calibration.lean'
_LISTED = 'domains/toy/challenges/worst_ratio/calibration.json'
_LATER = '2027-01-01T00:00:00+00:00'


class VerdictTest(fake_repo.TestCase):
    """One reader of verdicts, for seals, records, the ledger and the gate."""

    def test_the_verdict_of_a_review(self):
        path = self.root / 'review.md'
        # Bytes that are no UTF-8 have no verdict: no reader stops on them.
        for content, found in (
            (b'Fine.\n\nVERDICT: APPROVE\n\n', 'APPROVE'),
            (b'Fine.\nVERDICT:  REVISE \n', 'REVISE'),
            (b'VERDICT: APPROVE\nAnd more.\n', None),
            (b'ok\n\xff\nVERDICT: APPROVE\n', None),
            (b'', None),
        ):
            with self.subTest(content=content):
                path.write_bytes(content)
                self.assertEqual(attestations.verdict(path), found)
        self.assertIsNone(attestations.verdict(self.root / 'missing.md'))
        self.assertIsNone(attestations.verdict(self.root))
        self.assertIs(seal.verdict, attestations.verdict)


class KeyTest(unittest.TestCase):
    """Keys and times of records."""

    def test_the_key_of_a_record(self):
        self.assertEqual(attestations.stamp('2026-12-05T09:43:20+00:00'),
                         '20261205T094320Z')
        self.assertEqual(
            attestations.key(_UNIT, 'calibration', '2026-12-05T09:43:20+00:00'),
            f'{_UNIT}/calibration/20261205T094320Z')
        for text in ('2026-12-05T09:43:20', '2026-12-05T10:43:20+01:00',
                     '2026-12-05T09:43:20.5+00:00', 'today'):
            with self.subTest(text=text):
                with self.assertRaises(ValueError):
                    attestations.stamp(text)

    def test_a_time_with_a_zone_in_the_form_of_records(self):
        # Read alike on every version of Python: 3.10's fromisoformat reads
        # neither "Z" nor a fraction of 1, 2, 4, 5 or 7 digits.
        for text in ('2026-12-05T10:43:20.7+01:00', '2026-12-05T09:43:20Z',
                     '2026-12-05T09:43:20.5Z', '2026-12-05T09:43:20.12+00:00',
                     '2026-12-05T09:43:20.1234567+00:00',
                     '2026-12-05T09:43:20+00:00', '2026-12-05T04:13:20-05:30',
                     '2026-12-06T00:43:20.999999+15:00'):
            with self.subTest(text=text):
                self.assertEqual(attestations.canonical_time(text),
                                 '2026-12-05T09:43:20+00:00')
        for text in ('2026-12-05T09:43:20', '2026-12-05 09:43:20+00:00',
                     '2026-12-05T09:43:20+24:00', '2026-12-05T09:43:20+01:60',
                     '2026-12-05T09:43:60+00:00', '2026-02-30T09:43:20Z',
                     '2026-12-05T09:43:20.Z', '2026-12-05T9:43:20Z',
                     '2026-12-05T09:43:20z', 'today', ''):
            with self.subTest(text=text):
                with self.assertRaises(ValueError):
                    attestations.canonical_time(text)

    def test_the_time_reader_of_the_core(self):
        moment = freeze.read_time('2026-12-05T10:43:20.7+01:00')
        self.assertEqual(moment.utcoffset(), datetime.timedelta(hours=1))
        self.assertEqual(moment.microsecond, 700000)
        self.assertEqual(
            freeze.read_time('2026-12-05T09:43:20.1234567Z').microsecond,
            123456)
        self.assertIsNone(freeze.read_time(None))
        self.assertIsNone(freeze.read_time('2026-12-05T09:43:20'))


class RecordTestCase(fake_repo.TestCase):
    """A calibrated challenge, with the record its seal made."""

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)
        self.lock = freeze.read_lock(self.root)
        [(self.key, self.record)] = self.lock.attestations.items()
        self.reader = attestations.local_reader(self.root)

    def _problems(self,
                  record: dict | None = None,
                  lock: freeze.Lock | None = None,
                  name: str | None = None,
                  reader=None) -> list[str]:
        return attestations.problems(self.root, lock or self.lock, name or
                                     self.key, record or self.record, reader or
                                     self.reader)

    def _changed(self, **fields) -> dict:
        record = copy.deepcopy(self.record)
        record.update(fields)
        return record

    def _run(self) -> dict:
        return dict(self.reader(self.record['review']['run_id']))


class ValidityTest(RecordTestCase):
    """``problems``: one failing case per check."""

    def test_a_record_of_a_seal_is_valid_and_effective(self):
        self.assertEqual(self.record['origin'], 'seal')
        self.assertEqual(self._problems(), [])
        self.assertTrue(
            attestations.in_force(self.root, self.lock, self.key, self.record))
        self.assertEqual(
            attestations.effective(self.root, self.lock, _UNIT, 'calibration',
                                   self.reader), (self.key, self.record))
        self.assertEqual(attestations.records(self.lock, _UNIT, 'calibration'),
                         [(self.key, self.record)])
        self.assertEqual(attestations.records(self.lock, unit='toy'), [])
        self.assertEqual(attestations.revoked(self.lock), set())

    def test_the_form_and_the_key(self):
        sha = self.record['content']
        cases = (
            (self._changed(kind='recheck'), 'its kind'),
            (self._changed(origin='guess'), 'its origin'),
            (self._changed(recorded_at='2026-12-05T09:43:20Z'), 'not in UTC'),
            (self._changed(unit='toy@Worst'), 'is not a unit'),
            (self._changed(extra=1), 'its keys are not'),
            (self._changed(migrated_from=sha), 'its keys are not'),
            (self._changed(content={'a': 'b'}), '"content" is not an object'),
            (self._changed(content={}), 'its content is empty'),
            (self._changed(review={'run_id': 'x'}), 'its review is not'),
        )
        for record, words in cases:
            with self.subTest(words=words):
                self.assertIn(words, ' '.join(self._problems(record)))
        self.assertIn('its key is not',
                      ' '.join(self._problems(name=f'{self.key}1')))
        other = self._changed(unit='toy')
        self.assertIn(
            'a calibration is about a challenge',
            ' '.join(self._problems(other, name=attestations.key_of(other))))

    def test_the_material(self):
        listed = self._changed(files={_LISTED: self.record['files'][_LISTED]})
        self.assertIn('its files are not the material',
                      ' '.join(self._problems(listed)))
        (self.root / _STATEMENTS).write_text('def changed : Prop := True\n')
        self.assertEqual(
            self._problems(),
            [f'sealed.lock: {self.key}: {_STATEMENTS} is not as '
             'recorded'])

    def test_the_targets(self):
        raw = json.loads((self.root / _LISTED).read_text())
        raw['targets'] = raw['targets'][:-1]
        (self.root / _LISTED).write_text(json.dumps(raw))
        files = dict(self.record['files'],
                     **{_LISTED: freeze.digest(self.root / _LISTED)})
        self.assertIn('no "distinguish" target',
                      ' '.join(self._problems(self._changed(files=files))))
        (self.root / _LISTED).write_text('{')
        files = dict(self.record['files'],
                     **{_LISTED: freeze.digest(self.root / _LISTED)})
        self.assertIn(f'{_LISTED}: not JSON',
                      ' '.join(self._problems(self._changed(files=files))))

    def test_the_audit(self):
        proved = dict(self.record['audit']['proved'])
        first = sorted(proved)[0]
        cases = (
            ({
                'proofs': self.record['audit']['proofs'],
                'proved': {
                    **proved, first: ['sorryAx']
                }
            }, 'beyond the three standard ones: sorryAx'),
            ({
                'proofs': self.record['audit']['proofs'],
                'proved': {
                    name: axioms
                    for name, axioms in proved.items()
                    if name != first
                }
            }, 'other theorems than the targets'),
            ({
                'proofs': {
                    'lean/Other.lean': self.record['files'][_STATEMENTS]
                },
                'proved': proved
            }, 'proofs are not files of'),
            ({
                'proved': proved
            }, 'its audit is not an object'),
        )
        for audit, words in cases:
            with self.subTest(words=words):
                self.assertIn(
                    words, ' '.join(self._problems(self._changed(audit=audit))))

    def test_the_review(self):
        review = self.record['review']
        cases = (
            (dict(review,
                  file=challenges.calibration_review_file('toy',
                                                          'worst_ratio')),
             'its review is'),
            (dict(review, run_id='20261201T000000Z-setup_reviewer-fake-0'),
             'is not the one that the seal'),
            (dict(review, sha256='0' * 64), 'is not the review it records'),
            (dict(review, run_id='../x'), 'names no run'),
        )
        for changed, words in cases:
            with self.subTest(words=words):
                self.assertIn(
                    words,
                    ' '.join(self._problems(self._changed(review=changed))))
        # A record of origin attest rests on the review of the material.
        attested = self._changed(origin='attest')
        self.assertIn(
            'not domains/toy/challenges/worst_ratio/'
            'calibration_review_agent.md', ' '.join(self._problems(attested)))

    def test_the_review_file_approves(self):
        path = self.root / self.record['review']['file']
        path.write_text('Wrong.\n\nVERDICT: REVISE\n')
        review = dict(self.record['review'], sha256=freeze.digest(path))
        self.assertIn('does not end with "VERDICT: APPROVE"',
                      ' '.join(self._problems(self._changed(review=review))))

    def test_the_run_saw_what_the_record_holds(self):
        self.assertIn('cannot be read',
                      ' '.join(self._problems(reader=lambda run_id: None)))
        run = self._run()
        for field, value in (('role', 'reviewer'), ('status', 'voided'),
                             ('reviewed_unit', 'toy'), ('review_kind',
                                                        'calibration'),
                             ('reviewed_files', {}), ('reviewed_imports', {
                                 'x': '0' * 64
                             }), ('review_sha256', '0' * 64)):
            with self.subTest(field=field):
                changed = dict(run, **{field: value})
                self.assertIn(
                    field, ' '.join(
                        self._problems(reader=lambda run_id, run=changed: run)))

    def test_the_run_is_a_run_of_its_own(self):
        # One that an agent's run started inside it backs no record.
        nested = dict(self._run(), parent_run='modeler-run')
        self.assertIn('its review run was started inside the run modeler-run',
                      ' '.join(self._problems(reader=lambda run_id: nested)))

    def test_one_review_backs_one_record(self):
        other = self._changed(recorded_at=_LATER)
        lock = freeze.Lock(2, self.lock.units, {
            **self.lock.attestations,
            attestations.key_of(other): other
        })
        self.assertIn('one review backs one record',
                      ' '.join(self._problems(lock=lock)))

    def test_a_malformed_record_is_a_problem_not_a_crash(self):
        # As a caller may pass it, whatever ``freeze.parse_lock`` reads.
        for changed, words in ((self._changed(kind=['calibration']),
                                'its kind'), (self._changed(unit=[_UNIT]),
                                              'is not a unit'),
                               (self._changed(recorded_at=None), 'its time'),
                               (['not', 'an', 'object'], 'not an object')):
            with self.subTest(words=words):
                self.assertIn(words, ' '.join(self._problems(changed)))
                attestations.in_force(self.root, self.lock, self.key, changed)
        for changed in (self._changed(unit=[_UNIT]), ['x']):
            with self.subTest(changed=changed):
                self.assertFalse(
                    attestations.in_force(self.root, self.lock, self.key,
                                          changed))


class EffectiveForTest(RecordTestCase):
    """The record that counts for a key that a seal relies on."""

    def test_an_effective_record_counts_for_itself(self):
        self.assertEqual(
            attestations.effective_for(self.root, self.lock, self.key,
                                       self.reader), (self.key, self.record))
        self.assertEqual(attestations.unit_of(self.key), _UNIT)

    def test_a_key_of_no_record_of_evidence_counts_for_none(self):
        with fake_repo.at(_LATER):
            revoke = seal.revoke(self.root, self.key, 'Wrong.')
        lock = freeze.read_lock(self.root)
        for name in (revoke, f'{_UNIT}/calibration/20200101T000000Z', self.key):
            with self.subTest(name=name):
                self.assertIsNone(
                    attestations.effective_for(self.root, lock, name,
                                               self.reader))

    def _older(self, **fields) -> tuple[str, freeze.Lock]:
        """An older record of the same unit and kind, which rested on
        another review run, beside the effective one."""
        review = dict(self.record['review'],
                      run_id='20261101T000000Z-setup_reviewer-fake-0')
        old = self._changed(recorded_at='2026-11-01T00:00:00+00:00',
                            review=review,
                            **fields)
        name = attestations.key_of(old)
        return name, freeze.Lock(2, self.lock.units, {
            **self.lock.attestations, name: old
        })

    def test_a_record_of_the_same_bytes_counts_for_it(self):
        name, lock = self._older()
        self.assertTrue(self._problems(lock.attestations[name], lock, name))
        self.assertEqual(
            attestations.effective_for(self.root, lock, name, self.reader),
            (self.key, self.record))

    def _revoked(self, name: str, lock: freeze.Lock) -> freeze.Lock:
        """The lock with a revoke of the record of a key."""
        withdrawal = {
            'kind': 'revoke',
            'unit': _UNIT,
            'revokes': name,
            'reason': 'A target is too weak.',
            'recorded_at': '2026-11-02T00:00:00+00:00'
        }
        return freeze.Lock(2, lock.units, {
            **lock.attestations,
            attestations.key_of(withdrawal): withdrawal
        })

    def test_a_revoked_key_counts_through_no_record(self):
        # A revoke lasts: the record of the same bytes that counts now does
        # not count for the key that the revoke withdrew.
        name, lock = self._older()
        lock = self._revoked(name, lock)
        self.assertEqual(
            attestations.effective(self.root, lock, _UNIT, 'calibration',
                                   self.reader), (self.key, self.record))
        self.assertIsNone(
            attestations.effective_for(self.root, lock, name, self.reader))
        self.assertEqual(
            attestations.effective_for(self.root, lock, self.key, self.reader),
            (self.key, self.record))

    def test_the_revoked_twins_of_a_record(self):
        name, lock = self._older()
        self.assertEqual(attestations.revoked_twins(lock, self.record), [])
        lock = self._revoked(name, lock)
        self.assertEqual(attestations.revoked_twins(lock, self.record), [name])
        revoke = next(record for record in lock.attestations.values()
                      if record['kind'] == 'revoke')
        for record in (self._changed(files={_LISTED: '0' * 64}),
                       self._changed(imports={'x': '0' * 64}),
                       self._changed(content={'x': '0' * 64}),
                       self._changed(unit='toy@other'), revoke, ['x'], None):
            with self.subTest(record=record):
                self.assertEqual(attestations.revoked_twins(lock, record), [])

    def test_a_record_of_other_bytes_does_not_count_for_it(self):
        for field, value in (('content', {
                'x': '0' * 64
        }), ('files', {
                _LISTED: '0' * 64
        }), ('imports', {
                'x': '0' * 64
        })):
            with self.subTest(field=field):
                name, lock = self._older(**{field: value})
                self.assertEqual(
                    attestations.effective(self.root, lock, _UNIT,
                                           'calibration', self.reader)[0],
                    self.key)
                self.assertIsNone(
                    attestations.effective_for(self.root, lock, name,
                                               self.reader))


class EffectiveTest(RecordTestCase):
    """The record that counts: one in force and valid, or none."""

    def _attested(self) -> tuple[str, dict]:
        """A record of origin attest, about the same content, from a review
        of the calibration alone."""
        run = fake_repo.review(self.root, _UNIT, review_kind='calibration')
        record = self._changed(origin='attest',
                               recorded_at=_LATER,
                               review={
                                   'run_id':
                                       run.run_id,
                                   'backend':
                                       run.backend,
                                   'model':
                                       run.model,
                                   'endpoint':
                                       None,
                                   'file':
                                       challenges.calibration_review_file(
                                           'toy', 'worst_ratio'),
                                   'sha256':
                                       run.review_sha256,
                               })
        return attestations.key_of(record), record

    def test_two_records_in_force_count_as_none(self):
        key, record = self._attested()
        lock = freeze.Lock(2, self.lock.units, {
            **self.lock.attestations, key: record
        })
        self.assertEqual(self._problems(record, lock, key), [])
        self.assertEqual(self._problems(lock=lock), [])
        self.assertIsNone(
            attestations.effective(self.root, lock, _UNIT, 'calibration',
                                   self.reader))
        freeze.write_lock(self.root, lock)
        self.assertIn('2 calibrations', seal.uncalibrated(self.root, _UNIT))
        # Revoking one leaves the other.
        with fake_repo.at('2027-01-02T00:00:00+00:00'):
            seal.revoke(self.root, self.key, 'Superseded.')
        self.assertEqual(
            attestations.effective(self.root, freeze.read_lock(self.root),
                                   _UNIT, 'calibration', self.reader),
            (key, record))

    def test_a_record_about_other_content_is_out_of_force(self):
        seal.unseal(self.root, _UNIT)
        self.assertIsNone(
            attestations.effective(self.root, freeze.read_lock(self.root),
                                   _UNIT, 'calibration', self.reader))
        self.assertEqual(freeze.attested_files(self.root), {})
        path = self.root / 'domains/toy/challenges/worst_ratio.json'
        raw = json.loads(path.read_text())
        raw['upper']['baseline'] += ', Section 2'
        path.write_text(json.dumps(raw, indent=2) + '\n')
        with fake_repo.at(_LATER):
            seal.seal(self.root,
                      _UNIT,
                      fake_repo.review(self.root, _UNIT).run_id,
                      runner=fake_repo.lean_from_proved_file)
        lock = freeze.read_lock(self.root)
        self.assertFalse(
            attestations.in_force(self.root, lock, self.key, self.record))
        self.assertNotEqual(
            attestations.effective(self.root, lock, _UNIT, 'calibration',
                                   self.reader)[0], self.key)

    def test_revoke_records(self):
        with fake_repo.at(_LATER):
            name = seal.revoke(self.root, self.key, 'Wrong.')
        lock = freeze.read_lock(self.root)
        revoke = lock.attestations[name]
        self.assertEqual(self._problems(revoke, lock, name), [])
        self.assertEqual(attestations.revoked(lock), {self.key})
        self.assertIsNone(
            attestations.effective(self.root, lock, _UNIT, 'calibration',
                                   self.reader))
        for changed, words in ((dict(revoke, revokes=name),
                                'that a revoke can withdraw'),
                               (dict(revoke, reason=''), 'gives a reason'),
                               (dict(revoke, unit='toy@other'),
                                'that a revoke can withdraw')):
            with self.subTest(words=words):
                self.assertIn(
                    words, ' '.join(
                        self._problems(changed, lock,
                                       attestations.key_of(changed))))

    def test_the_readers_of_runs(self):
        run_id = self.record['review']['run_id']
        for read in (self.reader,
                     attestations.published_reader(self.root, _UNIT),
                     attestations.repository_reader(self.root, _UNIT)):
            self.assertIsNone(read('../../etc/passwd'))
            self.assertIsNone(read(None))
            self.assertEqual(read(run_id)['run_id'], run_id)
        published = self.root / 'domains/toy/runs' / run_id / 'run.json'
        published.write_text(json.dumps({'run_id': run_id, 'role': 'x'}))
        self.assertEqual(
            attestations.published_reader(self.root, _UNIT)(run_id)['role'],
            'x')
        self.assertEqual(
            attestations.repository_reader(self.root, _UNIT)(run_id)['role'],
            'x')
        # Only on this machine: a writer reads it, a judgment does not.
        published.unlink()
        self.assertEqual(self.reader(run_id)['run_id'], run_id)
        self.assertEqual(
            attestations.repository_reader(self.root, _UNIT)(run_id)['run_id'],
            run_id)
        self.assertIsNone(
            attestations.published_reader(self.root, _UNIT)(run_id))
        self.assertEqual(attestations.unit_home('toy:better_bound'),
                         'results/better_bound')


class MigrateRecordTest(fake_repo.TestCase):
    """A record of origin migrate: the review it rests on is older than
    the fields that runs record now."""

    def setUp(self):
        super().setUp()
        fake_repo.init_git(self.root)
        fake_repo.write_solvable(self.root, legacy=True)
        report = migration.migrate(self.root, ref='HEAD')
        self.assertEqual(report.problems, [])
        self.lock = freeze.read_lock(self.root)
        [(self.key, self.record)] = self.lock.attestations.items()

    def _problems(self,
                  record: dict,
                  lock: freeze.Lock | None = None,
                  reader=None) -> str:
        return ' '.join(
            attestations.problems(
                self.root, lock or self.lock, self.key, record, reader or
                attestations.local_reader(self.root)))

    def test_it_rests_on_a_seal_that_held_this_calibration(self):
        before = self.record['migrated_from']
        json_file = 'domains/toy/challenges/worst_ratio.json'
        cases = (
            # The review saw other statements than the record's.
            (dict(before, **{_STATEMENTS: '0' * 64}), 'did not see this '
             'calibration'),
            # Or none, or no JSON file of the challenge.
            ({
                name: sha for name, sha in before.items() if name != _STATEMENTS
            }, 'did not see this calibration'),
            ({
                name: sha for name, sha in before.items() if name != json_file
            }, 'is not the content with'),
            # Or another Lean file of the challenge than its content.
            (dict(before, **{f'{_LEAN}/Challenges/WorstRatio.lean': '0' * 64}),
             'changed after the review'),
        )
        for migrated_from, words in cases:
            with self.subTest(words=words):
                run = dict(attestations.local_reader(self.root)(
                    self.record['review']['run_id']),
                           reviewed_files=migrated_from)
                self.assertIn(
                    words,
                    self._problems(dict(self.record,
                                        migrated_from=migrated_from),
                                   reader=lambda run_id, run=run: run))

    def test_it_rests_on_a_run_older_than_the_migration(self):
        run = dict(attestations.local_reader(self.root)(
            self.record['review']['run_id']),
                   review_kind='content')
        self.assertIn(
            'as runs newer than the migration do',
            self._problems(self.record, reader=lambda run_id, run=run: run))
        # A published copy of an old run names the new fields, as None.
        run = dict(run, review_kind=None, reviewed_imports=None)
        self.assertEqual(
            self._problems(self.record, reader=lambda run_id, run=run: run), '')

    def test_a_hand_written_record_for_an_uncalibrated_challenge_fails(self):
        # A challenge in the current layout sealed by a run that saw no
        # calibration, which is added afterwards and never reviewed.
        root = self.root / 'other'
        root.mkdir()
        fake_repo.make(root)
        fake_repo.write_domain(root)
        fake_repo.legacy_seal(root, 'toy')
        fake_repo.write_challenge(
            root, record=fake_repo.challenge_record(calibrated=False))
        entry = fake_repo.legacy_seal(root, _UNIT)
        fake_repo.calibrate(root, kind='bound')
        unit = seal.parse_unit(_UNIT)
        run = attestations.local_reader(root)(entry['review']['run_id'])
        record = {
            'kind': 'calibration',
            'unit': _UNIT,
            'origin': 'migrate',
            'recorded_at': entry['sealed_at'],
            'content': entry['files'],
            'imports': seal.material_imports(root, unit),
            'files': seal.material_hashes(root, unit),
            'review': entry['review'],
            'audit': {
                'proofs': self.record['audit']['proofs'],
                'proved': self.record['audit']['proved']
            },
            'migrated_from': run['reviewed_files'],
        }
        name = attestations.key_of(record)
        lock = freeze.read_lock(root)
        lock = freeze.Lock(2, lock.units, {name: record})
        found = ' '.join(
            attestations.problems(root, lock, name, record,
                                  attestations.local_reader(root)))
        self.assertIn('did not see this calibration', found)
        self.assertNotIn('saw other files', found)
        freeze.write_lock(root, lock)
        self.assertIn('its migrated_from', seal.uncalibrated(root, _UNIT))

    def test_it_is_valid_without_the_new_fields_of_runs(self):
        self.assertEqual(self.record['origin'], 'migrate')
        run = attestations.local_reader(self.root)(
            self.record['review']['run_id'])
        self.assertNotIn('review_kind', run)
        self.assertEqual(run['reviewed_files'], self.record['migrated_from'])
        self.assertEqual(
            attestations.problems(self.root, self.lock, self.key, self.record,
                                  attestations.local_reader(self.root)), [])
        self.assertIsNone(seal.uncalibrated(self.root, _UNIT))

    def test_the_run_must_have_seen_the_files_before_the_migration(self):
        record = dict(self.record, migrated_from=self.record['content'])
        self.assertIn(
            'saw other files than migrated_from', ' '.join(
                attestations.problems(self.root, self.lock, self.key, record,
                                      attestations.local_reader(self.root))))


if __name__ == '__main__':
    unittest.main()
