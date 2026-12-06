"""Tests for ci.gate.seal_checks, through ci.gate.review_gate.

Each test plays one threat to the seals and the records of evidence: a forged
calibration, a record about the wrong content, a replayed review run, a
hidden change of what a seal imports, a rewritten seal, and the migration of
the seals, exact or not.
"""

import json
import unittest

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import freeze
from loopgt.core import migration
from loopgt.core import seal
from loopgt.records import scaffold
from ci.gate import seal_checks
from tests import fake_repo
from tests.ci import lock_fixture

_UNIT = lock_fixture.UNIT
_LEAN = lock_fixture.LEAN
_CHALLENGE_LEAN = f'{_LEAN}/Challenges/WorstRatio.lean'
_IMPORT = lock_fixture.IMPORT
_LATER = '2027-01-01T00:00:00+00:00'


class AttestedTest(lock_fixture.AttestCase):
    """A calibration attested after the seal, and forged ones."""

    def test_an_attested_calibration_passes(self):
        self._attest()
        self.assertEqual(self._problems(), [])

    def test_the_review_run_is_read_as_the_tree_publishes_it(self):
        # This machine has the run, but the tree does not: the gate never
        # reads runs/.
        key, record = self._attest(publish=False)
        self._assert_problem(
            self._problems(publish=False), f'{key}: the record of its review '
            f'run {record["review"]["run_id"]} cannot be read')

    def test_a_forged_calibration_fails(self):
        key, record = self._attest()
        self._keep('Attest')
        targets = sorted(record['audit']['proved'])
        for name, change, words in (
            ('a theorem that is no target',
             lambda audit: audit['proved'].update({'LoopGT.Toy.other': []}),
             'the audit proved other theorems than the targets'),
            ('a target left out', lambda audit: audit['proved'].pop(targets[0]),
             'the audit proved other theorems than the targets'),
            ('an axiom beyond the standard ones',
             lambda audit: audit['proved'].update({targets[0]: ['sorryAx']}),
             'from axioms beyond the three standard ones'),
            ('no proofs', lambda audit: audit.update({'proofs': {}}),
             'its audit\'s proofs are not files of'),
        ):
            with self.subTest(name=name):
                forged = json.loads(json.dumps(record))
                change(forged['audit'])
                self._replace(key, forged)
                self._assert_problem(self._problems(), words)
                self._back()

    def test_a_review_that_does_not_approve_fails(self):
        key, record = self._attest()
        review = self.root / record['review']['file']
        review.write_text('It misreads the question.\n\nVERDICT: REVISE\n')
        forged = json.loads(json.dumps(record))
        forged['review']['sha256'] = freeze.digest(review)
        self._replace(key, forged)
        problems = self._problems()
        self._assert_problem(problems, 'does not end with "VERDICT: APPROVE"')
        self._assert_problem(problems, 'its review run has another '
                             'review_sha256')

    def test_a_record_about_other_content_fails(self):
        key, record = self._attest()
        forged = json.loads(json.dumps(record))
        forged['content'][_CHALLENGE_LEAN] = lock_fixture.digest('older')
        self._replace(key, forged)
        problems = self._problems()
        self._assert_problem(
            problems, 'its review run has another reviewed_files than '
            'the record and the seal')
        self._assert_problem(
            problems, f'{key}: it is about other content than the seal of '
            f'{_UNIT} holds')

    def test_a_record_that_leaves_out_what_its_material_imports_fails(self):
        # The record and the published record of its run both leave out
        # what the material imports: nothing but the gate's own reading of
        # the material tells.
        fake_repo.calibrate(self.root, kind='bound')
        statements = (self.root / _LEAN /
                      'Challenges/WorstRatio/Calibration.lean')
        statements.write_text('module\n\npublic import '
                              'LoopGT.Domains.Toy.Statements\n\n'
                              f'{statements.read_text()}')
        run = fake_repo.review(self.root, _UNIT, review_kind='calibration')
        key, record = seal.attest(self.root,
                                  _UNIT,
                                  run.run_id,
                                  runner=fake_repo.lean_from_proved_file)
        imported = f'{_LEAN}/Statements.lean'
        self.assertIn(imported, record['imports'])
        self._replace(key, {**record, 'imports': {}})
        for path in (self.root / 'runs' / run.run_id / 'run.json',
                     self.root / 'domains/toy/runs' / run.run_id / 'run.json'):
            published = json.loads(path.read_text())
            del published['reviewed_imports'][imported]
            path.write_text(json.dumps(published))
        self._assert_problem(
            self._problems(), f'{key}: its imports are not what the material '
            f'of {_UNIT} imports now: they differ in {imported}')

    def test_an_attested_record_from_before_the_seal_fails(self):
        key, record = self._attest()
        earlier = {**record, 'recorded_at': '2026-11-01T00:00:00+00:00'}
        found = self._lock()
        self._write(
            freeze.Lock(
                found.schema, found.units, {
                    name: item
                    for name, item in found.attestations.items()
                    if name != key
                } | {attestations.key_of(earlier): earlier}))
        self._assert_problem(
            self._problems(), 'it is recorded at another time than the seal '
            f'of {_UNIT}, or before it')

    def test_a_second_record_in_force_fails(self):
        # Attested, unsealed and sealed again on the same bytes: the seal
        # adopts the record. A record of origin seal written beside it would
        # be valid too, and two calibrations count as none.
        key, record = self._attest()
        seal.unseal(self.root, _UNIT)
        with fake_repo.at(_LATER):
            self._seal(_UNIT)
        self.base = self._commit('Attest, unseal and seal again')
        entry = self._lock().units[_UNIT]
        second = {
            **record, 'origin': attestations.SEAL,
            'recorded_at': entry['sealed_at'],
            'review': entry['review'],
            'content': entry['files']
        }
        found = self._lock()
        self._write(
            freeze.Lock(found.schema, found.units, {
                **found.attestations,
                attestations.key_of(second): second
            }))
        self.assertIn('2 calibrations of', seal.uncalibrated(self.root, _UNIT))
        self._assert_problem(
            self._problems(), f'{key} of the same unit and kind is in force '
            'and valid too: a unit has one record of a kind that counts')

    def test_material_that_changed_after_its_review_fails(self):
        key, record = self._attest()
        listed = challenges.calibration_json('toy', 'worst_ratio')
        targets = json.loads((self.root / listed).read_text())
        targets['targets'] = targets['targets'][1:]
        (self.root / listed).write_text(json.dumps(targets))
        forged = json.loads(json.dumps(record))
        forged['files'][listed] = freeze.digest(self.root / listed)
        self._replace(key, forged)
        problems = self._problems()
        self._assert_problem(
            problems, f'{key}: its review run has another reviewed_files than '
            'the record and the seal')
        self._assert_problem(problems, 'its calibration has no "monotone"')

    def test_a_replayed_review_run_fails(self):
        key, record = self._attest()
        self.base = self._commit('Attest')
        # The same review backs a second record, a second later.
        replayed = {**record, 'recorded_at': '2027-02-01T00:00:00+00:00'}
        found = self._lock()
        self._write(
            freeze.Lock(found.schema, found.units, {
                **found.attestations,
                attestations.key_of(replayed): replayed
            }))
        self._assert_problem(self._problems(),
                             f'backs {key} too: one review backs one record')

    def test_the_founding_review_backs_no_attested_record(self):
        _, record = self._attest()
        founding = self._lock().units[_UNIT]['review']
        replayed = {
            **record, 'review': founding,
            'recorded_at': '2027-02-01T00:00:00+00:00'
        }
        found = self._lock()
        self._write(
            freeze.Lock(found.schema, found.units,
                        {attestations.key_of(replayed): replayed}))
        problems = self._problems()
        self._assert_problem(
            problems, f'its review is {founding["file"]}, not '
            f'{challenges.calibration_review_file("toy", "worst_ratio")}')

    def test_a_revoke_is_checked_for_its_form(self):
        key, _ = self._attest()
        self.base = self._commit('Attest')
        with fake_repo.at(_LATER):
            seal.revoke(self.root, key, 'A target tests the wrong side.')
        self.assertEqual(self._problems(), [])
        found = self._lock()
        revoke = f'{_UNIT}/revoke/20270101T000000Z'
        broken = {**found.attestations[revoke], 'revokes': 'toy/nothing'}
        self._replace(revoke, broken)
        self._assert_problem(self._problems(), 'which is not a record of')


class SealTest(lock_fixture.AttestCase):
    """Rule 4: every seal that a pull request adds or changes holds."""

    def _new_claim(self, publish: bool = True) -> list[str]:
        fake_repo.write_claim(self.root, claim='second_claim')
        (self.root / f'{_LEAN}/Claims/SecondClaim.lean').write_text(_IMPORT)
        self.base = self._commit('A second claim')
        self._seal('toy:second_claim', publish=publish)
        return self._problems(publish)

    def test_a_new_seal_passes_with_its_published_run(self):
        self.assertEqual(self._new_claim(), [])

    def test_a_new_seal_needs_the_published_record_of_its_run(self):
        self._assert_problem(
            self._new_claim(publish=False),
            'is not in the tree: a seal is delivered with the published '
            'record of the run that reviewed it')

    def test_a_hidden_import_fails(self):
        # The seal does not record what its claim imports.
        fake_repo.write_claim(self.root, claim='second_claim')
        (self.root / f'{_LEAN}/Claims/SecondClaim.lean').write_text(_IMPORT)
        self.base = self._commit('A second claim')
        self._seal('toy:second_claim')
        found = self._lock()
        entry = {**found.units['toy:second_claim'], 'imports': {}}
        self._write(
            freeze.Lock(found.schema, {
                **found.units, 'toy:second_claim': entry
            }, found.attestations))
        problems = self._problems()
        self._assert_problem(
            problems, 'its imports are not what toy:second_claim rests on now: '
            f'they differ in {_CHALLENGE_LEAN}')
        self._assert_problem(problems,
                             'the files it imports changed since review run')

    def test_a_seal_of_part_of_the_content_fails(self):
        fake_repo.write_claim(self.root, claim='second_claim')
        self.base = self._commit('A second claim')
        self._seal('toy:second_claim')
        found = self._lock()
        entry = found.units['toy:second_claim']
        files = dict(list(entry['files'].items())[:1])
        self._write(
            freeze.Lock(found.schema, {
                **found.units, 'toy:second_claim': {
                    **entry, 'files': files
                }
            }, found.attestations))
        self._assert_problem(self._problems(),
                             'its files are not the content of')

    def test_a_rewritten_seal_fails(self):
        # The owner changes a sealed challenge and rewrites its seal, with no
        # review of the new content.
        lean = self.root / _CHALLENGE_LEAN
        lean.write_text(lean.read_text().replace('True', 'False'))
        found = self._lock()
        entry = found.units[_UNIT]
        files = {**entry['files'], _CHALLENGE_LEAN: freeze.digest(lean)}
        self._write(
            freeze.Lock(found.schema, {
                **found.units, _UNIT: {
                    **entry, 'files': files
                }
            }, found.attestations))
        self._assert_problem(
            self._problems(), f'{_UNIT}: its files changed since review run '
            f'{entry["review"]["run_id"]} started')

    def test_a_review_that_is_no_utf_8_fails_without_a_traceback(self):
        fake_repo.write_claim(self.root, claim='second_claim')
        self.base = self._commit('A second claim')
        self._seal('toy:second_claim')
        review = self.root / 'results/second_claim/review.md'
        review.write_bytes(b'ok\n\xff\nSIGNIFICANCE: SUBSTANTIVE\n'
                           b'VERDICT: APPROVE\n')
        found = self._lock()
        entry = found.units['toy:second_claim']
        self._write(
            freeze.Lock(
                found.schema, {
                    **found.units, 'toy:second_claim': {
                        **entry, 'review': {
                            **entry['review'], 'sha256': freeze.digest(review)
                        }
                    }
                }, found.attestations))
        self._assert_problem(self._problems(),
                             'does not end with "VERDICT: APPROVE"')

    def test_a_seal_on_a_review_started_inside_another_run_fails(self):
        fake_repo.write_claim(self.root, claim='second_claim')
        self.base = self._commit('A second claim')
        self._seal('toy:second_claim')
        entry = self._lock().units['toy:second_claim']
        lock_fixture.publish_runs(self.root)
        published = self.root / (
            f'results/second_claim/runs/{entry["review"]["run_id"]}/run.json')
        run = json.loads(published.read_text())
        published.write_text(json.dumps({**run, 'parent_run': 'modeler-run'}))
        self._assert_problem(
            self._problems(), 'was started inside the run modeler-run: a '
            'review that a seal or a record rests on is a run of its own')

    def test_a_seal_on_another_kind_of_review_fails(self):
        fake_repo.write_claim(self.root, claim='second_claim')
        self.base = self._commit('A second claim')
        self._seal('toy:second_claim')
        found = self._lock()
        entry = found.units['toy:second_claim']
        published = self.root / (
            f'results/second_claim/runs/{entry["review"]["run_id"]}/run.json')
        lock_fixture.publish_runs(self.root)
        run = json.loads(published.read_text())
        published.write_text(json.dumps({**run, 'role': 'prover'}))
        self._assert_problem(
            self._problems(),
            'played "prover", but toy:second_claim needs a review by '
            '"reviewer"')


class DerivedTest(lock_fixture.GateCase):
    """Rule 4 for a solution: it relies on the calibration that counts."""

    _SOLUTION = 'toy:worst_ratio_lower_17_over_12'

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        (self.root / fake_repo.PROVED_FILE
        ).write_text('LoopGT.Toy.WorstRatioLower17Over12.solution\n')
        self._start()

    def _seal_solution(self) -> None:
        seal.seal_derived(self.root,
                          self._SOLUTION,
                          runner=fake_repo.lean_from_proved_file)

    def test_a_derived_seal_passes(self):
        self._seal_solution()
        self.assertEqual(self._problems(), [])

    def test_it_relies_on_the_effective_calibration_alone(self):
        self._seal_solution()
        self._keep('Seal the solution')
        found = self._lock()
        entry = found.units[self._SOLUTION]
        for relies_on in ([], [*entry['relies_on'], 'toy@other/calibration/x']):
            with self.subTest(relies_on=relies_on):
                self._write(
                    freeze.Lock(
                        found.schema, {
                            **found.units, self._SOLUTION: {
                                **entry, 'relies_on': relies_on
                            }
                        }, found.attestations))
                self._assert_problem(
                    self._problems(),
                    'not on the effective calibrations of its challenges')
                self._back()

    def _status(self, status: str) -> None:
        """Sets the status of the solution's result, as seal-solutions
        does."""
        path = self.root / 'results' / self._SOLUTION.partition(
            ':')[2] / 'result.json'
        record = json.loads(path.read_text())
        path.write_text(json.dumps({**record, 'status': status}, indent=2))

    def test_a_kept_seal_counts_on_a_record_of_the_same_bytes(self):
        self._seal_solution()
        self._status('verified')
        self._keep('Seal the solution')
        self.base = self.kept
        [key] = self._lock().units[self._SOLUTION]['relies_on']
        # The challenge is sealed again on the same files, after a new review
        # of its content: a new record replaces the one the solution names.
        targets = [
            target.theorem for target in challenges.load(
                self.root, 'toy', 'worst_ratio').calibration
        ]
        with (self.root / fake_repo.PROVED_FILE).open('a') as proved:
            proved.write(''.join(f'{theorem}\n' for theorem in targets))
        seal.unseal(self.root, _UNIT)
        with fake_repo.at(_LATER):
            self._seal(_UNIT)
        lock_fixture.publish_runs(self.root)
        head = self._commit('Seal the challenge again')
        found = self._lock()
        [new] = [
            name for name in found.attestations if name != key and
            found.attestations[name]['kind'] == attestations.CALIBRATION
        ]
        self.assertNotEqual(new, key)
        changed = fake_repo.git(self.root, 'diff', '--name-only', self.base,
                                head).split()
        touched = {self._SOLUTION.partition(':')[2]}
        report = seal_checks.check(self.root, self.base, changed, touched)
        self.assertEqual(
            [problem for problem in report.problems if 'relies on' in problem],
            [])
        # Withdrawn, with no record of the same bytes in its place: the seal
        # no longer rests on evidence that counts.
        with fake_repo.at('2027-01-02T00:00:00+00:00'):
            seal.revoke(self.root, new, 'A target is too weak.')
        head = self._commit('Revoke the calibration')
        changed = fake_repo.git(self.root, 'diff', '--name-only', self.base,
                                head).split()
        report = seal_checks.check(self.root, self.base, changed, touched)
        self._assert_problem(
            report.problems,
            f'{self._SOLUTION}: it relies on {key}, which is no longer '
            'effective, and no effective record of the same bytes replaced it')
        # Lowered to candidate, the solution claims nothing that rests on
        # the calibration, and its seal is left alone.
        self._status('candidate')
        head = self._commit('Lower the solution')
        changed = fake_repo.git(self.root, 'diff', '--name-only', self.base,
                                head).split()
        report = seal_checks.check(self.root, self.base, changed, touched)
        self.assertEqual(
            [problem for problem in report.problems if 'relies on' in problem],
            [])

    def test_a_calibration_whose_run_is_not_published_does_not_count(self):
        self._seal_solution()
        for path in (self.root / 'domains/toy/runs').glob('*setup_reviewer*'):
            for file in path.iterdir():
                file.unlink()
            path.rmdir()
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Unpublish')
        self.base = fake_repo.git(self.root, 'rev-parse', 'HEAD^')
        self._assert_problem(
            self._problems(publish=False),
            f'{_UNIT} has no effective calibration to rely on')


class LegacyForgeTest(lock_fixture.GateCase):
    """A new seal in the legacy layout: the audit of a calibration inside
    the entry, and no record of evidence. Only the migration of a seal made
    before the records keeps that layout for a while."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        self._seal('toy')
        fake_repo.write_question(self.root)
        self._start()

    def _forge(self, legacy: bool, audit: bool) -> list[str]:
        """Writes a challenge and a seal of it by hand, as seals were made
        before the records, but with its imports; returns the problems."""
        fake_repo.write_challenge(self.root, legacy=legacy)
        unit = seal.parse_unit(_UNIT)
        entry = fake_repo.legacy_seal(self.root, _UNIT)
        entry['imports'] = seal.imports(self.root, unit)
        if audit:
            targets = fake_repo.calibration_record('worst_ratio', 'bound')
            entry['calibration'] = {target['theorem']: [] for target in targets}
        else:
            entry.pop('calibration', None)
        found = self._lock()
        self._write(
            freeze.Lock(found.schema, {
                **found.units, _UNIT: entry
            }, found.attestations))
        return self._problems()

    def test_a_forged_calibration_in_the_legacy_layout_fails(self):
        problems = self._forge(legacy=True, audit=True)
        self._assert_problem(problems, 'it records the audit of a calibration')
        self._assert_problem(
            problems, 'its JSON file lists its calibration, which no seal '
            'holds since the records of evidence')
        # Nor does the core count it as calibrated.
        self.assertIn('which no seal made since the records of evidence holds',
                      seal.uncalibrated(self.root, _UNIT))

    def test_each_part_of_the_legacy_layout_fails_alone(self):
        self._assert_problem(self._forge(legacy=True, audit=False),
                             'its JSON file lists its calibration')
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        self._assert_problem(self._forge(legacy=False, audit=True),
                             'it records the audit of a calibration')


class MigrationTest(lock_fixture.GateCase):
    """Rule 5: the migration of the seals, exactly or not at all."""

    def setUp(self):
        super().setUp()
        # A lock shaped like the branch of the paper of 2026-12-05: a legacy
        # challenge with its audit, which two claims import, in schema 1.
        fake_repo.write_domain(self.root)
        fake_repo.legacy_seal(self.root, 'toy')
        fake_repo.write_question(self.root)
        fake_repo.write_challenge(self.root, legacy=True)
        fake_repo.legacy_seal(self.root, _UNIT)
        for claim in ('first_claim', 'second_claim'):
            fake_repo.write_claim(self.root, claim=claim)
            camel = ''.join(part.capitalize() for part in claim.split('_'))
            (self.root / f'{_LEAN}/Claims/{camel}.lean').write_text(_IMPORT)
            fake_repo.legacy_seal(self.root, f'toy:{claim}')
        self._start()

    def _migrate(self) -> migration.Report:
        report = migration.migrate(self.root, ref='HEAD')
        self.assertEqual(report.problems, [])
        return report

    def test_the_migration_passes(self):
        self._migrate()
        self.assertEqual(self._problems(), [])

    def test_a_migrated_seal_is_exactly_what_the_migration_makes(self):
        self._migrate()
        self._keep('Migrate')
        found = self._lock()
        for name, change in (
            ('another time', {
                'sealed_at': _LATER
            }),
            ('other imports', {
                'imports': {
                    f'{_LEAN}/Setup.lean': lock_fixture.digest('x')
                }
            }),
            ('another review', {
                'review': {
                    **found.units[_UNIT]['review'], 'model': 'other'
                }
            }),
        ):
            with self.subTest(name=name):
                self._write(
                    freeze.Lock(found.schema, {
                        **found.units, _UNIT: {
                            **found.units[_UNIT],
                            **change
                        }
                    }, found.attestations))
                problems = self._problems()
                self._assert_problem(
                    problems, f'{_UNIT}: its seal changes and records no '
                    'imports at the base, so the pull request may only migrate '
                    'it, and it is not what the migration of the seals makes')
                self.assertEqual(len(problems), 1, problems)
                self._back()

    def test_its_records_are_exactly_those_of_the_migration(self):
        self._migrate()
        self._keep('Migrate')
        found = self._lock()
        (key, record), = found.attestations.items()
        later = {**record, 'recorded_at': _LATER}
        for name, records, words in (
            ('a record left out', {}, 'which is missing'),
            ('another record', {
                key: {
                    **record, 'audit': {
                        **record['audit'], 'proved': {}
                    }
                }
            }, 'it is not the record that the migration'),
            ('one more', {
                key: record,
                attestations.key_of(later): later
            }, 'is appended only by the migration'),
        ):
            with self.subTest(name=name):
                self._write(freeze.Lock(found.schema, found.units, records))
                self._assert_problem(self._problems(), words)
                self._back()

    def test_it_changes_nothing_else(self):
        self._migrate()
        path = self.root / 'domains/toy/challenges/worst_ratio.json'
        raw = json.loads(path.read_text())
        raw['lower']['baseline'] += ' (changed)'
        path.write_text(json.dumps(raw))
        problems = self._problems()
        self._assert_problem(
            problems, 'domains/toy/challenges/worst_ratio.json: a pull '
            'request that migrates the seals changes nothing but')
        (self.root / 'notes.txt').write_text('More.\n')
        self._assert_problem(
            self._problems(), 'notes.txt: a pull request that '
            'migrates the seals')

    def test_a_migrate_record_without_a_migration_fails(self):
        self._migrate()
        self.base = self._commit('Migrate')
        found = self._lock()
        (key, record), = found.attestations.items()
        later = {**record, 'recorded_at': _LATER}
        self._write(
            freeze.Lock(found.schema, found.units, {
                key: record,
                attestations.key_of(later): later
            }))
        self._assert_problem(self._problems(),
                             'is appended only by the migration of a seal')


class PublishedReaderTest(fake_repo.TestCase):
    """The gate reads the runs that a tree publishes, and nothing else."""

    def test_it_reads_the_published_record_alone(self):
        run_id = '20261201T000000Z-setup_reviewer-fake-ab12'
        read = seal_checks.published_reader(self.root, _UNIT)
        local = self.root / 'runs' / run_id
        local.mkdir(parents=True)
        (local / 'run.json').write_text(json.dumps({'run_id': run_id}))
        self.assertIsNone(read(run_id))
        published = self.root / 'domains/toy/runs' / run_id
        published.mkdir(parents=True)
        (published / 'run.json').write_text(json.dumps({'run_id': 'other'}))
        self.assertIsNone(read(run_id))
        (published / 'run.json').write_text(json.dumps({'run_id': run_id}))
        self.assertEqual(read(run_id), {'run_id': run_id})
        for name in ('../x', 'not a run', run_id + '/..'):
            with self.subTest(name=name):
                self.assertIsNone(read(name))


if __name__ == '__main__':
    unittest.main()
