"""Tests for loopgt.core.migration, on locks shaped like the repository's."""

import json
import pathlib
import shutil
import unittest
from unittest import mock

from loopgt.core import attestations
from loopgt.core import freeze
from loopgt.core import migration
from loopgt.core import seal
from loopgt.records import scaffold
from tests import fake_repo

_LEAN = 'lean/LoopGT/Domains/Toy'
_UNIT = 'toy@worst_ratio'
_JSON = 'domains/toy/challenges/worst_ratio.json'
_LISTED = 'domains/toy/challenges/worst_ratio/calibration.json'
_QUESTION_LEAN = f'{_LEAN}/Challenges/WorstRatio.lean'
_STATEMENTS = f'{_LEAN}/Challenges/WorstRatio/Calibration.lean'
_CLAIMS = ('first_claim', 'second_claim')
_IMPORT = ('module\n\npublic import LoopGT.Domains.Toy.Challenges.WorstRatio\n'
           '\ndef Stmt_claim : Prop := True\n')


def _tree(root: pathlib.Path) -> dict[str, bytes]:
    """Every file below a root but git's, with its bytes."""
    return {
        path.relative_to(root).as_posix(): path.read_bytes()
        for path in sorted(root.rglob('*'))
        if path.is_file() and '.git' not in path.parts
    }


class MigrationTestCase(fake_repo.TestCase):
    """Writes locks shaped like the repository's before the migration.

    The repository has no history, so ``_migrate`` skips the history check,
    explicitly; a test case with a history says how to check it.
    """

    _HISTORY: dict = {'skip_history': True}

    def _main_shaped(self) -> None:
        """A frozen and sealed Setup, a sealed claim and two challenges
        sealed before calibrations existed, in schema 1."""
        fake_repo.write_domain(self.root)
        with (self.root / 'FROZEN').open('a') as frozen:
            frozen.write('domains/toy/domain.json\n'
                         f'{_LEAN}/Setup.lean\n{_LEAN}/Statements.lean\n')
        freeze.lock(self.root)
        fake_repo.legacy_seal(self.root, 'toy')
        fake_repo.write_claim(self.root)
        fake_repo.legacy_seal(self.root, 'toy:better_bound')
        for question in ('worst_ratio', 'another_one'):
            fake_repo.write_challenge(self.root,
                                      question=question,
                                      record=fake_repo.challenge_record(
                                          question, calibrated=False))
            fake_repo.legacy_seal(self.root, f'toy@{question}')

    def _paper_shaped(self, run_fields: dict | None = None) -> None:
        """A Setup, a challenge in the legacy layout with three files and its
        audit, and two claims that import it, all sealed in schema 1."""
        fake_repo.write_domain(self.root)
        fake_repo.legacy_seal(self.root, 'toy')
        fake_repo.write_question(self.root)
        fake_repo.write_challenge(self.root, legacy=True)
        fake_repo.legacy_seal(self.root, _UNIT)
        for claim in _CLAIMS:
            fake_repo.write_claim(self.root, claim=claim)
            camel = ''.join(part.capitalize() for part in claim.split('_'))
            (self.root / f'{_LEAN}/Claims/{camel}.lean').write_text(_IMPORT)
            fake_repo.legacy_seal(self.root, f'toy:{claim}', run_fields)

    def _migrate(self, **kwargs) -> migration.Report:
        report = migration.migrate(self.root, **self._HISTORY, **kwargs)
        self.assertEqual(report.problems, [])
        return report

    def _solution(self) -> str:
        """Adds a solution of the legacy challenge, sealed as seals were
        made before the attestations: with no imports and no relies_on.

        Returns:
            Its unit's name.
        """
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        name = 'toy:worst_ratio_lower_17_over_12'
        lock = freeze.read_lock(self.root)
        lock.units[name] = {
            'kind': 'claim',
            'domain': 'toy',
            'sealed_at': '2026-12-02T00:00:00+00:00',
            'files': seal.hashes(self.root, seal.parse_unit(name)),
            'derived': {
                'challenge': _UNIT,
                'side': 'lower',
                'value': '17/12',
                'theorem': 'LoopGT.Toy.WorstRatioLower17Over12.solution',
                'axioms': []
            },
        }
        (self.root / 'sealed.lock').write_text(json.dumps({'units': lock.units
                                                          }))
        return name


class MigrateTest(MigrationTestCase):
    """What the migration writes."""

    def test_a_lock_shaped_like_main(self):
        self._main_shaped()
        before = freeze.read_lock(self.root)
        levels = {name: seal.level(self.root, name) for name in before.units}
        self.assertEqual(levels['toy'], seal.HUMAN)
        self._migrate()
        after = freeze.read_lock(self.root)
        self.assertEqual((after.schema, after.attestations), (2, {}))
        for name, entry in before.units.items():
            with self.subTest(name=name):
                self.assertEqual(
                    {
                        key: value
                        for key, value in after.units[name].items()
                        if key != 'imports'
                    }, entry)
                self.assertEqual(seal.stale(self.root, name), [])
        self.assertEqual(after.units['toy']['imports'], {})
        after_levels = {
            name: seal.level(self.root, name) for name in before.units
        }
        self.assertEqual(after_levels, levels)
        self.assertEqual(freeze.check(self.root), [])

    def test_a_lock_shaped_like_the_paper_branch(self):
        self._paper_shaped()
        before = freeze.read_lock(self.root)
        old = before.units[_UNIT]
        targets = json.loads((self.root / _JSON).read_text())['calibration']
        self._migrate()
        after = freeze.read_lock(self.root)
        entry = after.units[_UNIT]
        self.assertNotIn('calibration', entry)
        self.assertEqual(sorted(entry['files']), [_JSON, _QUESTION_LEAN])
        self.assertEqual(entry['files'][_JSON],
                         freeze.digest(self.root / _JSON))
        self.assertEqual((entry['sealed_at'], entry['review']),
                         (old['sealed_at'], old['review']))
        raw = json.loads((self.root / _JSON).read_text())
        self.assertNotIn('calibration', raw)
        self.assertEqual((self.root / _JSON).read_text(),
                         json.dumps(raw, indent=2, ensure_ascii=False) + '\n')
        self.assertEqual(json.loads((self.root / _LISTED).read_text()), {
            'challenge': _UNIT,
            'targets': targets
        })
        [(key, record)] = after.attestations.items()
        self.assertEqual(key, f'{_UNIT}/calibration/20261201T000000Z')
        self.assertEqual(record['recorded_at'], old['sealed_at'])
        self.assertEqual(record['origin'], 'migrate')
        self.assertEqual(record['audit']['proved'], old['calibration'])
        self.assertEqual(record['migrated_from'], old['files'])
        self.assertEqual(record['files'][_STATEMENTS],
                         old['files'][_STATEMENTS])
        self.assertEqual(
            attestations.problems(self.root, after, key, record,
                                  attestations.local_reader(self.root)), [])
        self.assertIsNone(seal.uncalibrated(self.root, _UNIT))
        for claim in _CLAIMS:
            with self.subTest(claim=claim):
                self.assertEqual(
                    after.units[f'toy:{claim}']['imports'],
                    {_QUESTION_LEAN: freeze.digest(self.root / _QUESTION_LEAN)})
                self.assertEqual(seal.result_level(self.root, 'toy', claim),
                                 seal.AGENT)
        self.assertEqual(freeze.check(self.root), [])

    def test_a_second_run_changes_nothing(self):
        self._paper_shaped()
        self._migrate()
        tree = _tree(self.root)
        report = self._migrate()
        self.assertEqual((report.changed, report.history), ([], []))
        self.assertEqual(_tree(self.root), tree)

    def test_a_check_writes_nothing(self):
        self._paper_shaped()
        tree = _tree(self.root)
        report = self._migrate(check_only=True)
        self.assertIn(f'wrote {_LISTED}', report.changed)
        self.assertIn('sealed.lock: schema 2', report.changed)
        self.assertEqual(_tree(self.root), tree)

    def test_a_draft_in_the_legacy_layout_is_moved_too(self):
        self._main_shaped()
        fake_repo.write_challenge(self.root, question='draft_one', legacy=True)
        self._migrate()
        self.assertFalse(
            seal.challenges.legacy_calibration(self.root, 'toy', 'draft_one'))
        self.assertTrue(
            (self.root /
             'domains/toy/challenges/draft_one/calibration.json').is_file())
        self.assertNotIn('toy@draft_one', freeze.read_seals(self.root))

    def test_a_mixed_lock_keeps_the_entries_that_have_imports(self):
        self._paper_shaped()
        fake_repo.write_claim(self.root, claim='third_claim')
        seal.seal(self.root,
                  'toy:third_claim',
                  fake_repo.review(self.root, 'toy:third_claim').run_id,
                  runner=fake_repo.lean_ok)
        entry = freeze.read_seals(self.root)['toy:third_claim']
        self._migrate()
        self.assertEqual(freeze.read_seals(self.root)['toy:third_claim'], entry)

    def test_expected_is_what_migrate_wrote(self):
        self._paper_shaped()
        before = freeze.read_lock(self.root)
        base = _tree(self.root)
        self._migrate()
        after = freeze.read_lock(self.root)
        head = _tree(self.root)
        for name, entry in before.units.items():
            with self.subTest(name=name):
                unit = seal.parse_unit(name)
                found, record = migration.expected(
                    name,
                    entry,
                    base.get,
                    head.get,
                    seal.imports(self.root, unit),
                    seal.material_imports(self.root, unit),
                    proofs={
                        f'{_LEAN}/Challenges/WorstRatio/Calibration/Proof.lean':
                            freeze.digest(self.root /
                                          f'{_LEAN}/Challenges/WorstRatio/'
                                          'Calibration/Proof.lean')
                    })
                self.assertEqual(found, after.units[name])
                if name == _UNIT:
                    self.assertEqual(after.attestations,
                                     {attestations.key_of(record): record})
                else:
                    self.assertIsNone(record)

    def test_expected_refuses_another_change_of_the_json_file(self):
        self._paper_shaped()
        before = freeze.read_lock(self.root)
        base = _tree(self.root)
        self._migrate()
        head = _tree(self.root)
        raw = json.loads(head[_JSON])
        raw['kind'] = 'conjecture'
        head[_JSON] = json.dumps(raw).encode()
        unit = seal.parse_unit(_UNIT)
        with self.assertRaisesRegex(migration.MigrationError,
                                    'not its base version'):
            migration.expected(_UNIT, before.units[_UNIT], base.get, head.get,
                               seal.imports(self.root, unit))
        with self.assertRaisesRegex(migration.MigrationError, 'is migrated'):
            migration.expected(_UNIT,
                               freeze.read_seals(self.root)[_UNIT], base.get,
                               head.get, {})

    def test_a_solution_relies_on_the_migrated_calibration(self):
        self._paper_shaped()
        name = self._solution()
        self._migrate()
        after = freeze.read_lock(self.root)
        entry = after.units[name]
        self.assertEqual(entry['relies_on'], list(after.attestations))
        self.assertEqual(entry['imports'][_JSON],
                         freeze.digest(self.root / _JSON))
        self.assertEqual(seal.stale(self.root, name), [])

    def test_a_history_that_does_not_resolve_refuses(self):
        self._paper_shaped()
        tree = _tree(self.root)
        report = migration.migrate(self.root)
        self.assertEqual(report.problems, [
            'the trusted revision origin/main does not name a commit here, so '
            'the history cannot be compared: fetch it, name another, or skip '
            'the history check explicitly'
        ])
        self.assertEqual(_tree(self.root), tree)


class PreflightTest(MigrationTestCase):
    """What the migration refuses; it leaves the tree as it was."""

    def _refused(self, words: str) -> None:
        tree = _tree(self.root)
        report = migration.migrate(self.root, **self._HISTORY)
        self.assertIn(words, ' '.join(report.problems))
        self.assertEqual(_tree(self.root), tree)

    def test_changed_frozen_or_sealed_files(self):
        self._paper_shaped()
        (self.root / _QUESTION_LEAN).write_text('def x := 1\n')
        self._refused('MODIFIED (sealed)')

    def test_a_review_run_that_is_not_published(self):
        self._paper_shaped()
        run_id = freeze.read_seals(self.root)['toy']['review']['run_id']
        # On this machine only: the gate would not read it.
        shutil.rmtree(self.root / 'domains/toy/runs' / run_id)
        self._refused(f'the record of its review run {run_id} is not '
                      'published in domains/toy/runs/')

    def test_a_seal_that_imports_a_calibration(self):
        self._paper_shaped()
        fake_repo.write_claim(self.root, claim='third_claim')
        (self.root / f'{_LEAN}/Claims/ThirdClaim.lean').write_text(
            'module\n\npublic import '
            'LoopGT.Domains.Toy.Challenges.WorstRatio.Calibration\n')
        fake_repo.legacy_seal(self.root, 'toy:third_claim')
        self._refused('evidence, not content')

    def test_a_module_of_no_unit(self):
        self._paper_shaped()
        fake_repo.write_claim(self.root, claim='third_claim')
        (self.root / f'{_LEAN}/Lemmas').mkdir()
        (self.root / f'{_LEAN}/Lemmas/Helper.lean').write_text('module\n')
        (self.root / f'{_LEAN}/Claims/ThirdClaim.lean').write_text(
            'module\n\npublic import LoopGT.Domains.Toy.Lemmas.Helper\n')
        fake_repo.legacy_seal(self.root, 'toy:third_claim')
        self._refused('belongs to no unit')

    def test_a_calibration_in_both_places(self):
        self._paper_shaped()
        fake_repo.write_targets(self.root, fake_repo.calibration_record())
        self._refused(f'{_LISTED} exists')


class GitTestCase(MigrationTestCase):
    """A repository with a history, which the migration compares with
    ``HEAD``, as the owner's run compares it with ``origin/main``."""

    _HISTORY = {'ref': 'HEAD'}

    def setUp(self):
        super().setUp()
        fake_repo.init_git(self.root)
        self.base = fake_repo.git(self.root, 'rev-parse', 'HEAD')


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class WritingTest(GitTestCase):
    """The migration writes into the repository only once it has passed
    every check, and a check never writes there."""

    def test_a_check_writes_nothing_where_it_could_not_write(self):
        self._paper_shaped()
        # An empty folder where calibration.json goes, and the sealed files
        # read-only, as a run leaves them.
        (self.root / _LISTED).parent.mkdir()
        tree = _tree(self.root)
        with freeze.read_only(self.root):
            report = self._migrate(check_only=True)
        self.assertIn(f'wrote {_LISTED}', report.changed)
        self.assertEqual(_tree(self.root), tree)
        self.assertTrue((self.root / _LISTED).parent.is_dir())

    def test_a_migration_that_cannot_write_writes_nothing(self):
        self._paper_shaped()
        tree = _tree(self.root)
        with freeze.read_only(self.root):
            report = migration.migrate(self.root, **self._HISTORY)
        self.assertEqual(
            report.problems,
            [f'{_JSON}, sealed.lock cannot be written: nothing was written'])
        self.assertEqual(_tree(self.root), tree)
        self.assertFalse((self.root / _LISTED).parent.exists())

    def test_a_migration_that_fails_while_it_writes_is_undone(self):
        self._paper_shaped()
        tree = _tree(self.root)
        with mock.patch.object(freeze,
                               'write_lock',
                               side_effect=OSError('No space left')):
            report = migration.migrate(self.root, **self._HISTORY)
        self.assertEqual(
            report.problems,
            ['the migration stopped and was undone: No space left'])
        self.assertEqual(_tree(self.root), tree)
        self.assertFalse((self.root / _LISTED).parent.exists())

    def test_an_identical_reseal_of_a_migrated_challenge_keeps_its_solution(
            self):
        self._paper_shaped()
        name = self._solution()
        self._migrate()
        [old] = freeze.read_lock(self.root).attestations
        self.assertEqual(seal.unseal(self.root, _UNIT),
                         [*(f'toy:{claim}' for claim in _CLAIMS), name])
        # Its founding run predates what runs record now: a new review.
        run = fake_repo.review(self.root, _UNIT)
        with fake_repo.at('2027-01-01T00:00:00+00:00'):
            seal.seal(self.root,
                      _UNIT,
                      run.run_id,
                      runner=fake_repo.lean_from_proved_file)
        for unit in (name, *(f'toy:{claim}' for claim in _CLAIMS)):
            with self.subTest(unit=unit):
                self.assertEqual(seal.stale(self.root, unit), [])
        self.assertEqual(
            seal.result_level(self.root, 'toy', 'worst_ratio_lower_17_over_12'),
            seal.AGENT)
        self.assertEqual(freeze.check(self.root), [])
        lock = freeze.read_lock(self.root)
        [new] = set(lock.attestations) - {old}
        self.assertEqual(lock.attestations[new]['origin'], 'seal')
        self.assertEqual(
            attestations.effective_for(
                self.root, lock, old,
                attestations.repository_reader(self.root, _UNIT))[0], new)


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class HistoryTest(GitTestCase):
    """The history compares what the claims import with the commit their
    review runs started from."""

    def _sealed_on(self, commit: str) -> None:
        self._paper_shaped({'base_commit': commit})
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Seal.')

    def test_a_trusted_revision_that_does_not_resolve_refuses(self):
        self._sealed_on(self.base)
        tree = _tree(self.root)
        report = migration.migrate(self.root, ref='origin/mian')
        self.assertIn('the trusted revision origin/mian does not name a commit',
                      ' '.join(report.problems))
        self.assertEqual((report.history, _tree(self.root)), ([], tree))
        # Skipped explicitly, it is not compared at all.
        report = migration.migrate(self.root,
                                   ref='origin/mian',
                                   skip_history=True)
        self.assertEqual((report.problems, report.history), ([], []))

    def test_a_commit_unknown_here_cannot_be_compared(self):
        self._sealed_on('0' * 40)
        report = migration.migrate(self.root, ref='HEAD')
        self.assertEqual(report.problems, [])
        self.assertEqual({verdict.detail for verdict in report.history},
                         {f'{"0" * 40} is not a commit known here'})

    def test_a_file_that_the_migration_rewrites_is_compared_as_it_was(self):
        self._paper_shaped()
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Write.')
        commit = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        # A solution sealed with a review that started from that commit: it
        # rests on the challenge's JSON file, which the migration rewrites.
        name = 'toy:worst_ratio_lower_17_over_12'
        fake_repo.legacy_seal(self.root, name, {'base_commit': commit})
        report = self._migrate()
        self.assertEqual(
            sorted((verdict.file, verdict.status)
                   for verdict in report.history
                   if verdict.unit == name), [(_JSON, migration.SAME),
                                              (_QUESTION_LEAN, migration.SAME)])

    def test_files_as_they_were_reviewed(self):
        self._paper_shaped()
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Write.')
        commit = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        for claim in _CLAIMS:
            seal.unseal(self.root, f'toy:{claim}')
            fake_repo.legacy_seal(self.root, f'toy:{claim}',
                                  {'base_commit': commit})
        report = self._migrate()
        self.assertEqual(
            [(verdict.unit, verdict.status) for verdict in report.history],
            [('toy:first_claim', migration.SAME),
             ('toy:second_claim', migration.SAME)])

    def test_a_file_that_differs_refuses_unless_its_unit_is_accepted(self):
        # The claims were reviewed on a commit where the challenge's Lean
        # file did not exist yet.
        self._sealed_on(self.base)
        tree = _tree(self.root)
        report = migration.migrate(self.root, ref='HEAD')
        self.assertEqual([verdict.status for verdict in report.history],
                         [migration.DIFFERENT, migration.DIFFERENT])
        self.assertEqual(len(report.problems), 2)
        self.assertEqual(_tree(self.root), tree)
        report = migration.migrate(self.root,
                                   accept=('toy:first_claim',
                                           'toy:second_claim'),
                                   ref='HEAD')
        self.assertEqual(report.problems, [])
        self.assertEqual(len(freeze.read_lock(self.root).attestations), 1)

    def test_a_commit_out_of_reach_cannot_be_compared(self):
        fake_repo.git(self.root, 'switch', '-q', '-c', 'side')
        (self.root / 'side.txt').write_text('side\n')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Side.')
        side = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        fake_repo.git(self.root, 'switch', '-q', 'main')
        self._sealed_on(side)
        report = migration.migrate(self.root, ref='main')
        self.assertEqual(report.problems, [])
        self.assertEqual({verdict.status for verdict in report.history},
                         {migration.UNVERIFIABLE})
        self.assertIn('is not reachable from main', report.history[0].detail)


if __name__ == '__main__':
    unittest.main()
