"""Tests for loopgt.core.seal and the sealed-file checks in freeze."""

import json
import shutil
import subprocess
import unittest

from loopgt.core import attestations
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import seal
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.records import scaffold
from tests import fake_repo

_SETUP = 'lean/LoopGT/Domains/Toy/Setup.lean'


class SealTestCase(fake_repo.TestCase):
    """Base class: a fake repository with one draft domain."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)

    def _seal(self, unit: str = 'toy', **kwargs) -> dict:
        record = kwargs.pop('record', None) or fake_repo.review(self.root, unit)
        return seal.seal(self.root,
                         unit,
                         record.run_id,
                         runner=kwargs.pop('runner',
                                           fake_repo.lean_from_proved_file),
                         **kwargs)


class LevelTest(SealTestCase):
    """Review levels of setups and claims."""

    def test_level_of_new_domain_is_draft(self):
        self.assertEqual(seal.level(self.root, 'toy'), seal.DRAFT)

    def test_level_of_unknown_or_malformed_unit_is_draft(self):
        for name in ('nope', 'Bad Name', 'toy:nope', 'toy:'):
            with self.subTest(name=name):
                self.assertEqual(seal.level(self.root, name), seal.DRAFT)

    def test_level_after_seal_is_agent(self):
        self._seal()
        self.assertEqual(seal.level(self.root, 'toy'), seal.AGENT)

    def test_level_after_human_freeze_is_human(self):
        with (self.root / 'FROZEN').open('a') as frozen:
            frozen.write('domains/toy/domain.json\n'
                         'lean/LoopGT/Domains/Toy/Setup.lean\n'
                         'lean/LoopGT/Domains/Toy/Statements.lean\n')
        self.assertEqual(seal.level(self.root, 'toy'), seal.DRAFT)
        freeze.lock(self.root)
        self.assertEqual(seal.level(self.root, 'toy'), seal.HUMAN)

    def test_level_human_needs_every_file_of_the_unit(self):
        with (self.root / 'FROZEN').open('a') as frozen:
            frozen.write('domains/toy/domain.json\n')
        freeze.lock(self.root)
        self.assertEqual(seal.level(self.root, 'toy'), seal.DRAFT)

    def test_level_drops_to_draft_when_a_file_joins_a_sealed_unit(self):
        self._seal()
        (self.root / 'domains' / 'toy' /
         'checkers.py').write_text('CHECKERS = {}\n')
        self.assertEqual(seal.level(self.root, 'toy'), seal.DRAFT)

    def test_agents_notes_on_a_domain_are_not_part_of_a_sealed_unit(self):
        self._seal()
        for name in ('findings.md', 'frontier.md'):
            for text in ('First.\n', 'Second.\n'):
                with self.subTest(name=name, text=text):
                    (self.root / 'domains' / 'toy' / name).write_text(text)
                    self.assertEqual(seal.level(self.root, 'toy'), seal.AGENT)
                    self.assertEqual(freeze.check(self.root), [])

    def test_result_level_is_the_lowest_of_setup_and_claim(self):
        self._seal()
        self.assertEqual(seal.result_level(self.root, 'toy', 'calibration_1'),
                         seal.AGENT)
        fake_repo.write_claim(self.root)
        self.assertEqual(seal.result_level(self.root, 'toy', 'better_bound'),
                         seal.DRAFT)
        self._seal('toy:better_bound')
        self.assertEqual(seal.result_level(self.root, 'toy', 'better_bound'),
                         seal.AGENT)


class SealTest(SealTestCase):
    """What ``seal`` accepts and what it refuses."""

    def test_seal_records_files_and_reviewer(self):
        entry = self._seal()
        self.assertEqual(entry['kind'], 'setup')
        self.assertEqual(sorted(entry['files']), [
            'domains/toy/domain.json',
            'lean/LoopGT/Domains/Toy/Setup.lean',
            'lean/LoopGT/Domains/Toy/Statements.lean',
        ])
        self.assertEqual(entry['review']['backend'], 'fake')
        self.assertEqual(entry['review']['file'],
                         'domains/toy/setup_review_agent.md')
        self.assertEqual(freeze.read_seals(self.root), {'toy': entry})
        self.assertEqual(freeze.check(self.root), [])

    def test_seal_includes_checkers_and_fixtures(self):
        pack = self.root / 'domains' / 'toy'
        (pack / 'checkers.py').write_text('CHECKERS = {}\n')
        (pack / 'fixtures' / 'valid').mkdir(parents=True)
        (pack / 'fixtures' / 'valid' / '.gitkeep').write_text('')
        entry = self._seal()
        self.assertIn('domains/toy/checkers.py', entry['files'])
        self.assertIn('domains/toy/fixtures/valid/.gitkeep', entry['files'])

    def test_seal_refuses_without_nonempty_or_calibration_target(self):
        for kinds in (('calibration',), ('nonempty',), ('research',)):
            with self.subTest(kinds=kinds):
                fake_repo.write_domain(self.root, kinds=kinds)
                with self.assertRaisesRegex(seal.SealError, 'target'):
                    self._seal()

    def test_seal_refuses_failing_checker_selftest(self):
        (self.root / 'domains' / 'toy' / 'checkers.py'
        ).write_text('CHECKERS = {"t": lambda data: (True, "ok")}\n')
        with self.assertRaisesRegex(seal.SealError, 'self-test failed'):
            self._seal()

    def test_seal_refuses_review_that_does_not_approve(self):
        for verdict in ('REVISE', 'REJECT', ''):
            with self.subTest(verdict=verdict):
                record = fake_repo.review(self.root, 'toy', verdict=verdict)
                with self.assertRaisesRegex(seal.SealError, 'does not end'):
                    self._seal(record=record)
                (self.root / 'domains' / 'toy' /
                 'setup_review_agent.md').unlink(missing_ok=True)

    def test_seal_refuses_when_files_changed_after_the_review(self):
        record = fake_repo.review(self.root, 'toy')
        (self.root / _SETUP).write_text('def setup := 2\n')
        with self.assertRaisesRegex(seal.SealError, 'changed since review'):
            self._seal(record=record)

    def test_seal_refuses_when_the_reviewer_edited_the_unit(self):

        def edit(cwd):
            (cwd / _SETUP).write_text('def setup := 2\n')

        record = fake_repo.review(self.root, 'toy', during=edit)
        with self.assertRaisesRegex(seal.SealError, 'changed since review'):
            self._seal(record=record)

    def test_seal_refuses_run_of_another_role_or_unit(self):
        fake_repo.write_domain(self.root, 'other')
        other = fake_repo.review(self.root, 'other')
        with self.assertRaisesRegex(seal.SealError, 'reviewed "other"'):
            self._seal(record=other)
        prover = runner.run(self.root,
                            'prover',
                            fake_repo.BACKEND,
                            backends.Settings(),
                            executor=lambda *args: 0,
                            environ={})
        with self.assertRaisesRegex(seal.SealError, 'played "prover"'):
            self._seal(record=prover)

    def test_seal_refuses_unknown_or_unfinished_review_run(self):
        with self.assertRaisesRegex(seal.SealError, 'cannot read review run'):
            seal.seal(self.root, 'toy', 'no-such-run')
        record = fake_repo.review(self.root, 'toy')
        path = self.root / 'runs' / record.run_id / 'run.json'
        data = json.loads(path.read_text())
        data['status'] = 'failed'
        path.write_text(json.dumps(data))
        with self.assertRaisesRegex(seal.SealError, 'status "failed"'):
            self._seal(record=record)

    def test_seal_refuses_when_lean_build_fails_or_lean_is_missing(self):
        record = fake_repo.review(self.root, 'toy')
        with self.assertRaisesRegex(seal.SealError, 'lake build'):
            self._seal(record=record, runner=lambda command, cwd: (1, 'boom'))

        def no_lean(command, cwd):
            raise lean_audit.LeanNotFoundError('lake not found.')

        with self.assertRaisesRegex(seal.SealError, '--skip-build'):
            self._seal(record=record, runner=no_lean)
        self.assertEqual(seal.level(self.root, 'toy'), seal.DRAFT)
        self._seal(record=record, runner=no_lean, skip_build=True)
        self.assertEqual(seal.level(self.root, 'toy'), seal.AGENT)

    def test_seal_refuses_unit_that_is_not_a_draft(self):
        record = fake_repo.review(self.root, 'toy')
        self._seal(record=record)
        with self.assertRaisesRegex(seal.SealError, 'already sealed'):
            self._seal(record=record)

    def test_seal_refuses_a_unit_that_has_a_seal_whatever_its_files(self):
        record = fake_repo.review(self.root, 'toy')
        before = self._seal(record=record)
        (self.root / _SETUP).write_text('def setup := 2\n')
        self.assertEqual(seal.level(self.root, 'toy'), seal.DRAFT)
        with self.assertRaisesRegex(seal.SealError, 'unseal it first'):
            self._seal(record=record)
        self.assertEqual(freeze.read_seals(self.root), {'toy': before})

    def test_seal_refuses_a_unit_that_is_frozen(self):
        with (self.root / 'FROZEN').open('a') as frozen:
            frozen.write('domains/toy/domain.json\n'
                         'lean/LoopGT/Domains/Toy/Setup.lean\n'
                         'lean/LoopGT/Domains/Toy/Statements.lean\n')
        freeze.lock(self.root)
        with self.assertRaisesRegex(seal.SealError, 'level "human"'):
            self._seal()

    def test_seal_records_the_review_kind_and_imports_of_the_run(self):
        record = fake_repo.review(self.root, 'toy')
        self.assertEqual(record.review_kind, 'content')
        self.assertEqual(record.reviewed_imports, {})
        self.assertEqual(
            record.review_sha256,
            freeze.digest(self.root / 'domains/toy/setup_review_agent.md'))
        entry = self._seal(record=record)
        self.assertEqual(entry['imports'], {})
        self.assertNotIn('calibration', entry)

    def test_seal_refuses_a_run_made_before_runs_recorded_imports(self):
        record = fake_repo.review(self.root, 'toy')
        path = self.root / 'runs' / record.run_id / 'run.json'
        for field in ('review_kind', 'reviewed_imports', 'review_sha256'):
            with self.subTest(field=field):
                data = json.loads(path.read_text())
                data[field] = None
                path.write_text(json.dumps(data))
                with self.assertRaisesRegex(seal.SealError, 'again'):
                    self._seal(record=record)
                path.write_text(json.dumps(record.__dict__))

    def test_seal_refuses_a_review_file_changed_after_the_run(self):
        record = fake_repo.review(self.root, 'toy')
        review = self.root / 'domains/toy/setup_review_agent.md'
        review.write_text('Changed.\n\nVERDICT: APPROVE\n')
        with self.assertRaisesRegex(seal.SealError, 'not the review that'):
            self._seal(record=record)

    def test_seal_refuses_a_calibration_review_of_the_content(self):
        fake_repo.write_challenge(self.root)
        self._seal()
        record = fake_repo.review(self.root,
                                  'toy@worst_ratio',
                                  review_kind='calibration')
        with self.assertRaisesRegex(seal.SealError, 'not its content'):
            self._seal('toy@worst_ratio', record=record)

    def test_seal_claim_needs_a_sealed_setup(self):
        fake_repo.write_claim(self.root)
        with self.assertRaisesRegex(seal.SealError, 'still a draft'):
            self._seal('toy:better_bound')
        self._seal()
        entry = self._seal('toy:better_bound')
        self.assertEqual(entry['kind'], 'claim')
        self.assertEqual(entry['review']['file'],
                         'results/better_bound/review.md')
        self.assertEqual(sorted(entry['files']), [
            'domains/toy/claims/better_bound.json',
            'lean/LoopGT/Domains/Toy/Claims/BetterBound.lean',
        ])

    def test_review_run_must_use_the_reviewing_role(self):
        with self.assertRaisesRegex(run_record.RunRefusedError,
                                    'setup_reviewer'):
            fake_repo.review(self.root, 'toy', role='prover')

    def test_unseal_returns_the_unit_to_draft(self):
        self._seal()
        self.assertEqual(seal.unseal(self.root, 'toy'), [])
        self.assertEqual(seal.level(self.root, 'toy'), seal.DRAFT)
        with self.assertRaisesRegex(seal.SealError, 'not sealed'):
            seal.unseal(self.root, 'toy')


class ChallengeSealTest(SealTestCase):
    """Challenge units: their names, files, levels and seals."""

    _UNIT = 'toy@worst_ratio'

    def test_parse_unit_reads_a_challenge(self):
        unit = seal.parse_unit(self._UNIT)
        self.assertEqual((unit.kind, unit.domain, unit.question, unit.claim),
                         (seal.CHALLENGE, 'toy', 'worst_ratio', None))
        self.assertEqual(unit.reviewer_role, seal.SETUP_REVIEWER_ROLE)
        self.assertEqual(seal.review_file(unit),
                         'domains/toy/challenges/worst_ratio_review_agent.md')
        for name in ('toy@', '@q', 'toy@Q', 'toy@q:x', 'Toy@q'):
            with self.subTest(name=name):
                with self.assertRaises(seal.SealError):
                    seal.parse_unit(name)

    def test_seal_a_challenge_on_a_sealed_setup(self):
        files = fake_repo.write_challenge(self.root)
        self.assertEqual(seal.level(self.root, self._UNIT), seal.DRAFT)
        with self.assertRaisesRegex(seal.SealError, 'still a draft'):
            self._seal(self._UNIT)
        self._seal()
        builds = []

        def build(command, cwd):
            if list(command[:2]) == ['lake', 'build']:
                builds.append(command[-1])
            return fake_repo.lean_from_proved_file(command, cwd)

        entry = self._seal(self._UNIT, runner=build)
        self.assertEqual(entry['kind'], seal.CHALLENGE)
        # The calibration is evidence, recorded beside the seal.
        self.assertEqual(sorted(entry['files']), sorted(files))
        self.assertEqual(len(files), 2)
        self.assertNotIn('calibration', entry)
        self.assertEqual(entry['review']['file'],
                         'domains/toy/challenges/worst_ratio_review_agent.md')
        self.assertEqual(builds[:3], [
            'LoopGT.Domains.Toy', 'LoopGT.Domains.Toy.Challenges.WorstRatio',
            'LoopGT.Domains.Toy.Challenges.WorstRatio.Calibration'
        ])
        lock = freeze.read_lock(self.root)
        self.assertEqual(lock.schema, 2)
        [(key, record)] = lock.attestations.items()
        self.assertEqual(
            key, f'{self._UNIT}/calibration/' +
            entry['sealed_at'][:19].replace('-', '').replace(':', '') + 'Z')
        self.assertEqual(
            (record['origin'], record['content'], record['review']),
            ('seal', entry['files'], entry['review']))
        self.assertEqual(sorted(record['files']), [
            'domains/toy/challenges/worst_ratio/calibration.json',
            'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration.lean'
        ])
        space = fake_repo.calibration_namespace()
        self.assertEqual(record['audit']['proved'], {
            f'{space}.lowerMonotone': [],
            f'{space}.notTheMisreading': []
        })
        self.assertEqual(list(record['audit']['proofs']), [
            'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration/'
            'Proof.lean'
        ])
        self.assertIsNone(seal.uncalibrated(self.root, self._UNIT))
        self.assertEqual(seal.level(self.root, self._UNIT), seal.AGENT)
        self.assertEqual(freeze.check(self.root), [])
        self.assertIn(
            'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration.lean',
            freeze.protected_files(self.root))

    def test_seal_refuses_a_malformed_challenge(self):
        self._seal()
        record = fake_repo.challenge_record()
        record['lower']['baseline'] = 'no link'
        fake_repo.write_challenge(self.root, record=record)
        with self.assertRaisesRegex(seal.SealError, 'baseline'):
            self._seal(self._UNIT)

    def test_seal_refuses_a_challenge_that_does_not_build(self):
        self._seal()
        fake_repo.write_challenge(self.root)

        def build(command, cwd):
            del cwd  # Unused.
            return (1, 'error') if 'Challenges' in command[-1] else (0, '')

        with self.assertRaisesRegex(seal.SealError, 'Challenges.WorstRatio'):
            self._seal(self._UNIT, runner=build)

    def test_a_claim_that_imports_a_challenge_takes_its_level(self):
        self._seal()
        fake_repo.write_challenge(self.root)
        fake_repo.write_claim(self.root)
        statement = (self.root /
                     'lean/LoopGT/Domains/Toy/Claims/BetterBound.lean')
        statement.write_text(
            'module\n\npublic import LoopGT.Domains.Toy.Challenges.WorstRatio\n'
            '\ndef Stmt_claim : Prop := True\n')
        self._seal('toy:better_bound')
        levels = seal.statement_levels(self.root, 'toy', 'better_bound')
        self.assertEqual(levels[self._UNIT], seal.DRAFT)
        self.assertEqual(seal.result_level(self.root, 'toy', 'better_bound'),
                         seal.DRAFT)
        self._seal(self._UNIT)
        self.assertEqual(seal.result_level(self.root, 'toy', 'better_bound'),
                         seal.AGENT)


class CalibrationSealTest(SealTestCase):
    """A challenge is sealed only with a calibration that the audit proves,
    and only a calibrated challenge's solutions are sealed."""

    _UNIT = 'toy@worst_ratio'

    def setUp(self):
        super().setUp()
        self._seal()

    def _write(self, **changes) -> None:
        record = fake_repo.challenge_record()
        record.update(changes)
        fake_repo.write_challenge(self.root, record=record)

    def test_a_challenge_without_a_calibration_is_refused(self):
        fake_repo.write_challenge(
            self.root, record=fake_repo.challenge_record(calibrated=False))
        with self.assertRaisesRegex(seal.SealError, 'has no calibration'):
            self._seal(self._UNIT)

    def test_a_challenge_in_the_legacy_layout_is_refused(self):
        fake_repo.write_challenge(self.root, legacy=True)
        with self.assertRaisesRegex(
                seal.SealError, 'move the calibration to .*/worst_ratio/'
                'calibration.json'):
            self._seal(self._UNIT)
        self.assertEqual(seal.level(self.root, self._UNIT), seal.DRAFT)

    def test_a_statement_file_of_the_calibration_is_needed(self):
        fake_repo.write_challenge(self.root)
        (self.root / 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/'
         'Calibration.lean').unlink()
        with self.assertRaisesRegex(seal.SealError, 'missing files'):
            self._seal(self._UNIT)

    def test_the_run_must_have_seen_the_calibration_as_it_is(self):
        fake_repo.write_challenge(self.root)
        record = fake_repo.review(self.root, self._UNIT)
        statements = (self.root / 'lean/LoopGT/Domains/Toy/Challenges/'
                      'WorstRatio/Calibration.lean')
        statements.write_text(statements.read_text() + '-- changed\n')
        with self.assertRaisesRegex(seal.SealError,
                                    'calibration changed since'):
            self._seal(self._UNIT, record=record)
        self.assertEqual(freeze.read_lock(self.root).attestations, {})
        # With the build skipped, the material is not checked, and nothing
        # calibrates the challenge.
        entry = self._seal(self._UNIT, record=record, skip_build=True)
        self.assertEqual(sorted(entry['files']), [
            'domains/toy/challenges/worst_ratio.json',
            'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean'
        ])
        self.assertIn('no calibration',
                      seal.uncalibrated(self.root, self._UNIT))

    def test_a_failing_record_writes_nothing(self):
        fake_repo.write_challenge(self.root)
        record = fake_repo.review(self.root, self._UNIT)
        self._seal(self._UNIT, record=record)
        [key] = freeze.read_lock(self.root).attestations
        seal.revoke(self.root, key, 'A target is wrong.')
        seal.unseal(self.root, self._UNIT)
        before = (self.root / 'sealed.lock').read_bytes()
        # The run backs the revoked record already: one review backs one
        # record, so the new seal and its record are refused together.
        with self.assertRaisesRegex(seal.SealError, 'one review backs one'):
            with fake_repo.at('2027-01-01T00:00:00+00:00'):
                self._seal(self._UNIT, record=record)
        self.assertEqual((self.root / 'sealed.lock').read_bytes(), before)
        self.assertEqual(seal.level(self.root, self._UNIT), seal.DRAFT)

    def test_a_kind_that_a_side_needs_is_required(self):
        record = fake_repo.challenge_record()
        record['upper'] = dict(record['lower'], predicate='LowersUpperBound')
        fake_repo.write_challenge(self.root, record=record)
        with self.assertRaisesRegex(seal.SealError,
                                    'no "monotone" target on the "upper" side'):
            self._seal(self._UNIT)

    def test_a_calibration_that_is_not_proved_is_refused(self):
        calibration = fake_repo.calibration_record()
        calibration[1]['theorem'] += 'Unproved'.lower()
        self._write(calibration=calibration)
        with self.assertRaisesRegex(seal.SealError,
                                    'notTheMisreadingunproved: sorry'):
            self._seal(self._UNIT)
        self.assertEqual(seal.level(self.root, self._UNIT), seal.DRAFT)

    def test_a_seal_with_the_build_skipped_is_not_calibrated(self):
        fake_repo.write_challenge(self.root)
        entry = self._seal(self._UNIT, skip_build=True)
        self.assertNotIn('calibration', entry)
        self.assertEqual(freeze.read_lock(self.root).attestations, {})
        self.assertEqual(seal.level(self.root, self._UNIT), seal.AGENT)
        self.assertIn('no calibration of toy@worst_ratio is in force',
                      seal.uncalibrated(self.root, self._UNIT))

    def test_a_challenge_with_no_calibration_is_sealed_with_the_build_skipped(
            self):
        fake_repo.write_challenge(
            self.root, record=fake_repo.challenge_record(calibrated=False))
        self._seal(self._UNIT, skip_build=True)
        self.assertEqual(seal.level(self.root, self._UNIT), seal.AGENT)
        self.assertIn('no calibration',
                      seal.uncalibrated(self.root, self._UNIT))

    def test_a_challenge_sealed_before_calibrations_keeps_its_level(self):
        fake_repo.write_challenge(
            self.root, record=fake_repo.challenge_record(calibrated=False))
        fake_repo.legacy_seal(self.root, self._UNIT)
        self.assertEqual(len(freeze.read_seals(self.root)[self._UNIT]['files']),
                         2)
        self.assertEqual(seal.level(self.root, self._UNIT), seal.AGENT)
        self.assertEqual(seal.stale(self.root, self._UNIT), [])
        self.assertIn('no calibration',
                      seal.uncalibrated(self.root, self._UNIT))

    def test_a_legacy_seal_keeps_the_rule_of_its_layout(self):
        fake_repo.write_challenge(self.root, legacy=True)
        entry = fake_repo.legacy_seal(self.root, self._UNIT)
        self.assertEqual(len(entry['files']), 3)
        self.assertEqual(seal.level(self.root, self._UNIT), seal.AGENT)
        self.assertIsNone(seal.uncalibrated(self.root, self._UNIT))
        self.assertEqual(freeze.check(self.root), [])
        lock = freeze.read_lock(self.root)
        # A seal that records its imports was made since the records of
        # evidence, and seal refuses the legacy layout: it is a forgery.
        forged = {
            **lock.units[self._UNIT], 'imports':
                seal.imports(self.root, seal.parse_unit(self._UNIT))
        }
        freeze.write_lock(
            self.root, freeze.Lock(2, {
                **lock.units, self._UNIT: forged
            }, {}))
        self.assertIn('which no seal made since the records of evidence holds',
                      seal.uncalibrated(self.root, self._UNIT))
        del lock.units[self._UNIT]['calibration']
        freeze.write_lock(self.root, lock)
        self.assertIn('records no audit',
                      seal.uncalibrated(self.root, self._UNIT))

    def test_only_a_sealed_challenge_is_calibrated(self):
        fake_repo.write_challenge(self.root)
        self.assertIn('is a draft', seal.uncalibrated(self.root, self._UNIT))
        self.assertIn('not a challenge', seal.uncalibrated(self.root, 'toy'))


class SealDerivedTest(fake_repo.TestCase):
    """Solutions are sealed without a review, after the audit."""

    _UNIT = 'toy:worst_ratio_lower_17_over_12'
    _THEOREM = 'LoopGT.Toy.WorstRatioLower17Over12.solution'

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')

    def _prove(self, root=None) -> None:
        ((root or self.root) /
         fake_repo.PROVED_FILE).write_text(f'{self._THEOREM}\n')

    def _seal(self, **kwargs) -> dict:
        return seal.seal_derived(self.root,
                                 self._UNIT,
                                 runner=kwargs.pop(
                                     'runner', fake_repo.lean_from_proved_file),
                                 **kwargs)

    def test_a_solution_of_an_uncalibrated_challenge_is_refused(self):
        self._prove()
        [key] = freeze.read_lock(self.root).attestations
        seal.revoke(self.root, key, 'Its distinguishing target is wrong.')
        with self.assertRaisesRegex(seal.SealError, 'not calibrated'):
            self._seal()

    def test_a_challenge_in_the_legacy_layout_is_refused(self):
        root = self.root.parent / f'{self.root.name}-legacy'
        root.mkdir()
        self.addCleanup(shutil.rmtree, root)
        fake_repo.make(root)
        fake_repo.write_solvable(root, legacy=True)
        scaffold.new_solution(root, 'worst_ratio', 'lower', '17/12')
        self._prove(root)
        self.assertIsNone(seal.uncalibrated(root, 'toy@worst_ratio'))
        with self.assertRaisesRegex(seal.SealError, 'migrate the seals'):
            seal.seal_derived(root,
                              self._UNIT,
                              runner=fake_repo.lean_from_proved_file)

    def test_a_calibration_that_no_longer_holds_is_refused(self):
        self._prove()

        def broken(command, cwd):
            if (list(command[:2]) != ['lake', 'build'] and
                    '.Calibration.' in fake_repo.checked_theorem(command)):
                return 0, fake_repo.checked_output('sorryAx', command=command)
            return fake_repo.lean_from_proved_file(command, cwd)

        with self.assertRaisesRegex(seal.SealError,
                                    'does not prove its calibration'):
            self._seal(runner=broken)

    def test_a_proved_solution_is_sealed_without_a_review(self):
        self._prove()
        entry = self._seal()
        self.assertNotIn('review', entry)
        self.assertEqual(
            entry['derived'], {
                'challenge': 'toy@worst_ratio',
                'side': 'lower',
                'value': '17/12',
                'theorem': self._THEOREM,
                'axioms': []
            })
        self.assertEqual(sorted(entry['files']), [
            'domains/toy/claims/worst_ratio_lower_17_over_12.json',
            'lean/LoopGT/Domains/Toy/Claims/WorstRatioLower17Over12.lean'
        ])
        # It rests on the challenge's Lean file and its JSON file, and on the
        # calibration that made the challenge solvable.
        self.assertEqual(sorted(entry['imports']), [
            'domains/toy/challenges/worst_ratio.json',
            'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean'
        ])
        self.assertEqual(entry['relies_on'],
                         list(freeze.read_lock(self.root).attestations))
        self.assertEqual(seal.level(self.root, self._UNIT), seal.AGENT)
        self.assertEqual(seal.stale(self.root, self._UNIT), [])
        self.assertEqual(freeze.check(self.root), [])

    def test_a_solution_whose_calibration_is_revoked_is_stale(self):
        self._prove()
        self._seal()
        self.assertEqual(
            seal.result_level(self.root, 'toy', 'worst_ratio_lower_17_over_12'),
            seal.AGENT)
        [key
        ] = entry_keys = freeze.read_seals(self.root)[self._UNIT]['relies_on']
        self.assertEqual(len(entry_keys), 1)
        seal.revoke(self.root, key, 'A target does not test what it says.')
        self.assertEqual(seal.stale(self.root, self._UNIT),
                         [f'{key}, which it relies on, is no longer effective'])
        self.assertEqual(
            seal.result_level(self.root, 'toy', 'worst_ratio_lower_17_over_12'),
            seal.DRAFT)
        self.assertEqual(
            seal.result_stale(self.root, 'toy', 'worst_ratio_lower_17_over_12'),
            [
                f'{self._UNIT}: {key}, which it relies on, is no longer '
                'effective'
            ])
        self.assertEqual(seal.level(self.root, self._UNIT), seal.AGENT)

    def _reseal_challenge(self, body: str) -> tuple[str, str]:
        """Seals the solution, unseals its challenge and seals it again on
        the same content after a new review whose file reads ``body``.

        Returns:
            The key of the record the solution relies on, and the key of the
            one that the new seal wrote.
        """
        self._prove()
        [old] = self._seal()['relies_on']
        self.assertEqual(seal.unseal(self.root, 'toy@worst_ratio'),
                         [self._UNIT])
        run = fake_repo.review(self.root, 'toy@worst_ratio', body=body)
        with fake_repo.at('2027-01-01T00:00:00+00:00'):
            seal.seal(self.root,
                      'toy@worst_ratio',
                      run.run_id,
                      runner=fake_repo.lean_from_proved_file)
        [new] = set(freeze.read_lock(self.root).attestations) - {old}
        return old, new

    def _check_replaced(self, old: str, new: str) -> None:
        """Checks that the solution counts on the record that replaced the
        one it relies on."""
        self.assertEqual(seal.stale(self.root, self._UNIT), [])
        self.assertEqual(
            seal.result_level(self.root, 'toy', 'worst_ratio_lower_17_over_12'),
            seal.AGENT)
        self.assertEqual(freeze.check(self.root), [])
        lock = freeze.read_lock(self.root)
        reader = attestations.repository_reader(self.root, 'toy@worst_ratio')
        self.assertEqual(
            attestations.effective(self.root, lock, 'toy@worst_ratio',
                                   'calibration', reader)[0], new)
        self.assertEqual(
            attestations.effective_for(self.root, lock, old, reader),
            (new, lock.attestations[new]))

    def test_an_identical_reseal_of_its_challenge_keeps_it_fresh(self):
        # The new review has other words: the old record is out of force.
        self._check_replaced(*self._reseal_challenge('Still right.'))

    def test_an_identical_reseal_with_the_same_review_keeps_it_fresh(self):
        # The new review file has the digest that the old record names: it
        # is in force, and invalid, as its run is not the new seal's.
        self._check_replaced(*self._reseal_challenge('Looks right.'))

    def test_a_reseal_of_its_challenge_on_other_material_makes_it_stale(self):
        statements = (self.root / 'lean/LoopGT/Domains/Toy/Challenges/'
                      'WorstRatio/Calibration.lean')
        self._prove()
        [old] = self._seal()['relies_on']
        seal.unseal(self.root, 'toy@worst_ratio')
        statements.write_text(statements.read_text() + '-- Clearer.\n')
        run = fake_repo.review(self.root, 'toy@worst_ratio')
        with fake_repo.at('2027-01-01T00:00:00+00:00'):
            seal.seal(self.root,
                      'toy@worst_ratio',
                      run.run_id,
                      runner=fake_repo.lean_from_proved_file)
        lock = freeze.read_lock(self.root)
        # The old record attests other bytes: out of force, and no check
        # fails on it. The new one is effective, but about other material.
        self.assertFalse(
            freeze.record_in_force(self.root, lock, old,
                                   lock.attestations[old]))
        self.assertEqual(freeze.check(self.root), [])
        self.assertIsNone(seal.uncalibrated(self.root, 'toy@worst_ratio'))
        self.assertIsNone(
            attestations.effective_for(
                self.root, lock, old,
                attestations.repository_reader(self.root, 'toy@worst_ratio')))
        self.assertEqual(seal.stale(self.root, self._UNIT),
                         [f'{old}, which it relies on, is no longer effective'])

    def test_a_sealed_solution_is_not_sealed_again(self):
        self._prove()
        self._seal()
        with self.assertRaisesRegex(seal.SealError, 'already sealed'):
            self._seal()

    def test_an_unproved_solution_is_refused(self):
        with self.assertRaisesRegex(seal.SealError, 'sorry'):
            self._seal()
        self.assertEqual(seal.level(self.root, self._UNIT), seal.DRAFT)

    def test_a_literature_axiom_is_refused(self):

        def lean(command, cwd):
            del cwd  # Unused.
            if list(command[:2]) == ['lake', 'build']:
                return 0, ''
            return 0, fake_repo.checked_output('LoopGT.Registry.fact')

        with self.assertRaisesRegex(seal.SealError, 'standard axioms'):
            self._seal(runner=lean)

    def test_a_changed_template_is_refused(self):
        self._prove()
        statement = (self.root / 'lean/LoopGT/Domains/Toy/Claims/'
                     'WorstRatioLower17Over12.lean')
        statement.write_text(statement.read_text() + '-- more\n')
        with self.assertRaisesRegex(seal.SealError, 'is not what'):
            self._seal()

    def test_a_draft_challenge_is_refused(self):
        self._prove()
        seal.unseal(self.root, 'toy@worst_ratio')
        with self.assertRaisesRegex(seal.SealError, 'still a draft'):
            self._seal()

    def test_an_ordinary_claim_is_refused(self):
        fake_repo.write_claim(self.root)
        with self.assertRaisesRegex(seal.SealError, 'names no challenge'):
            seal.seal_derived(self.root,
                              'toy:better_bound',
                              runner=fake_repo.lean_ok)
        with self.assertRaisesRegex(seal.SealError, 'not a claim'):
            seal.seal_derived(self.root, 'toy', runner=fake_repo.lean_ok)

    def test_the_audit_tree_must_hold_the_same_proof(self):
        audit_root = self.root.parent / f'{self.root.name}-audit'
        shutil.copytree(self.root, audit_root)
        self.addCleanup(shutil.rmtree, audit_root)
        self._prove(audit_root)
        entry = self._seal(audit_root=audit_root)
        self.assertEqual(entry['derived']['theorem'], self._THEOREM)
        seal.unseal(self.root, self._UNIT)
        proof = (audit_root / 'lean/LoopGT/Domains/Toy/Claims/'
                 'WorstRatioLower17Over12/Proof.lean')
        proof.write_text(proof.read_text() + '-- another proof\n')
        with self.assertRaisesRegex(seal.SealError, 'other files'):
            self._seal(audit_root=audit_root)


class SealedProtectionTest(SealTestCase):
    """Sealed files are protected like frozen files."""

    def setUp(self):
        super().setUp()
        self._seal()

    def _run(self, action) -> run_record.RunRecord:

        def executor(argv, cwd, env, stdin):
            del argv, env, stdin  # Unused.
            action(cwd)
            return 0

        return runner.run(self.root,
                          'prover',
                          fake_repo.BACKEND,
                          backends.Settings(),
                          executor=executor,
                          environ={})

    def test_check_reports_modified_sealed_file(self):
        (self.root / _SETUP).write_text('def setup := 2\n')
        self.assertEqual(freeze.check(self.root),
                         [f'{_SETUP}: MODIFIED (sealed)'])

    def test_check_reports_unreadable_seal_file(self):
        (self.root / 'sealed.lock').write_text('not json')
        problems = freeze.check(self.root)
        self.assertEqual(len(problems), 1)
        self.assertIn('sealed.lock is unreadable', problems[0])

    def test_run_that_edits_a_sealed_file_is_voided(self):

        def edit(cwd):
            path = cwd / _SETUP
            path.chmod(0o644)
            path.write_text('def setup := 2\n')

        record = self._run(edit)
        self.assertEqual(record.status, run_record.VOIDED)
        self.assertEqual(record.frozen_violations, (f'{_SETUP}: MODIFIED',))

    def test_run_that_unseals_is_voided(self):

        def unseal(cwd):
            (cwd / 'sealed.lock').chmod(0o644)
            seal.unseal(cwd, 'toy')

        record = self._run(unseal)
        self.assertEqual(record.status, run_record.VOIDED)
        self.assertIn('sealed.lock: MODIFIED', record.frozen_violations)

    def test_run_that_seals_something_is_voided(self):
        fake_repo.write_domain(self.root, 'other')

        def self_seal(cwd):
            (cwd / 'sealed.lock').chmod(0o644)
            units = freeze.read_seals(cwd)
            units['other'] = {'files': {}}
            (cwd / 'sealed.lock').write_text(json.dumps({'units': units}))

        record = self._run(self_seal)
        self.assertEqual(record.status, run_record.VOIDED)

    def test_clean_run_leaves_sealed_files_alone(self):
        self.assertTrue(self._run(lambda cwd: None).ok)


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class SealAgainstRefTest(SealTestCase):
    """Seals are append-only with respect to a trusted revision."""

    def setUp(self):
        super().setUp()
        self._seal()
        self._git('init', '-q')
        self._git('add', '-A')
        self._git('-c', 'user.name=t', '-c', 'user.email=t@example.com',
                  'commit', '-q', '-m', 'baseline')

    def _git(self, *args: str) -> None:
        subprocess.run(['git', *args],
                       cwd=self.root,
                       check=True,
                       capture_output=True)

    def test_new_seal_is_accepted(self):
        fake_repo.write_domain(self.root, 'other')
        self._seal('other')
        self.assertEqual(freeze.check_against_ref(self.root, 'HEAD'), [])

    def test_resealing_an_existing_unit_is_reported(self):
        seal.unseal(self.root, 'toy')
        (self.root / _SETUP).write_text('def setup := 2\n')
        self._seal()
        self.assertEqual(freeze.check(self.root), [])
        self.assertEqual(freeze.check_against_ref(self.root, 'HEAD'),
                         ['sealed.lock: unit "toy" differs from revision HEAD'])

    def test_removing_a_seal_is_reported(self):
        seal.unseal(self.root, 'toy')
        self.assertEqual(freeze.check_against_ref(self.root, 'HEAD'),
                         ['sealed.lock: unit "toy" differs from revision HEAD'])


class SealCertificateTest(fake_repo.TestCase):
    """A solution sealed on a certificate that its checker accepts."""

    _CLAIM = 'worst_ratio_lower_17_over_12'

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root, certified=True)
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              certificate=True)
        self.path = self.root / 'results' / self._CLAIM / 'certificate.json'

    def _certify(self, number: str, value: str = '17/12') -> None:
        self.path.write_text(json.dumps(fake_repo.certificate(value, number)))

    def test_an_accepted_certificate_is_sealed_with_the_claim(self):
        self._certify('2')
        entry = seal.seal_derived(self.root,
                                  f'toy:{self._CLAIM}',
                                  runner=fake_repo.lean_from_proved_file)
        self.assertEqual(entry['derived']['certificate'],
                         f'results/{self._CLAIM}/certificate.json')
        self.assertNotIn('theorem', entry['derived'])
        self.assertIn(f'results/{self._CLAIM}/certificate.json', entry['files'])
        self.assertEqual(seal.level(self.root, f'toy:{self._CLAIM}'),
                         seal.AGENT)
        self._certify('3')
        self.assertIn(
            f'results/{self._CLAIM}/certificate.json: MODIFIED '
            '(sealed)', freeze.check(self.root))

    def test_a_rejected_certificate_is_refused(self):
        self._certify('1')
        with self.assertRaisesRegex(seal.SealError, 'the checker rejects'):
            seal.seal_derived(self.root,
                              f'toy:{self._CLAIM}',
                              runner=fake_repo.lean_from_proved_file)
        self._certify('2', value='2')
        with self.assertRaisesRegex(seal.SealError, 'data.value'):
            seal.seal_derived(self.root,
                              f'toy:{self._CLAIM}',
                              runner=fake_repo.lean_from_proved_file)

    def test_a_challenge_must_name_a_type_that_the_domain_checks(self):
        seal.unseal(self.root, 'toy@worst_ratio')
        record = json.loads(
            (self.root / 'domains/toy/challenges/worst_ratio.json').read_text())
        record['lower']['certificate']['type'] = 'unknown_type'
        fake_repo.write_challenge(self.root, record=record)
        review = fake_repo.review(self.root, 'toy@worst_ratio')
        with self.assertRaisesRegex(seal.SealError, 'unknown_type'):
            seal.seal(self.root,
                      'toy@worst_ratio',
                      review.run_id,
                      runner=fake_repo.lean_ok)


class SealReductionTest(fake_repo.TestCase):
    """A reduction is sealed once its hypothesis is sealed too."""

    _CLAIM = 'worst_ratio_lower_17_over_12_assuming_big_conjecture'

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              assuming='big_conjecture')
        (self.root / fake_repo.PROVED_FILE).write_text(
            'LoopGT.Toy.WorstRatioLower17Over12AssumingBigConjecture.'
            'solution\n')

    def test_a_draft_hypothesis_is_refused_then_sealed(self):
        with self.assertRaisesRegex(seal.SealError,
                                    'toy@big_conjecture is still a draft'):
            seal.seal_derived(self.root,
                              f'toy:{self._CLAIM}',
                              runner=fake_repo.lean_from_proved_file)
        # The hypothesis gets its calibration before its review.
        fake_repo.write_challenge(self.root,
                                  question='big_conjecture',
                                  record=fake_repo.challenge_record(
                                      'big_conjecture', kind='conjecture'))
        seal.seal(self.root,
                  'toy@big_conjecture',
                  fake_repo.review(self.root, 'toy@big_conjecture').run_id,
                  runner=fake_repo.lean_from_proved_file)
        entry = seal.seal_derived(self.root,
                                  f'toy:{self._CLAIM}',
                                  runner=fake_repo.lean_from_proved_file)
        self.assertEqual(entry['derived']['assuming'], 'big_conjecture')
        self.assertEqual(seal.result_level(self.root, 'toy', self._CLAIM),
                         seal.AGENT)
        self.assertEqual(entry['relies_on'],
                         sorted(freeze.read_lock(self.root).attestations))
        self.assertEqual(len(entry['relies_on']), 2)
        self.assertIn('domains/toy/challenges/big_conjecture.json',
                      entry['imports'])


if __name__ == '__main__':
    unittest.main()
