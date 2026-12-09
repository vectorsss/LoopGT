"""Tests for loopgt.core.lean_audit, with a fake Lean runner."""

import json
import pathlib
import tempfile
import threading
import time
import unittest

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from tests import fake_lean
from tests import fake_repo

_THEOREM = 'LoopGT.Toy.main'
_STATEMENT = 'LoopGT.Toy.Stmt_main'
_CLAIM_THEOREM = 'LoopGT.Toy.BetterBound.betterBound'
_CLAIM_STATEMENT = 'LoopGT.Toy.BetterBound.Stmt_betterBound'
_CLAIM_MODULE = 'LoopGT.Domains.Toy.Claims.BetterBound'
_PROOF_MODULE = f'{_CLAIM_MODULE}.Proof'


def _check(theorem: str, statement: str, *imports: str) -> list[str]:
    """The command that checks ``theorem`` against ``statement``."""
    return [
        'lake', 'env', 'lean', '--run',
        str(lean_audit.CHECK_PROGRAM), theorem, statement, *imports
    ]


def _check_claim(theorem: str, statement: str, *imports: str) -> list[str]:
    """The command that checks a claim, whose statement may not hold
    vacuously."""
    command = _check(theorem, statement, *imports)
    return command[:5] + [lean_audit.CLAIM_FLAG] + command[5:]


def _mismatch(reason: str) -> str:
    return lean_audit.REPORT_PREFIX + json.dumps({
        'status': 'mismatch',
        'reason': reason
    })


def _with_statement_module(output: str, command) -> str:
    """Adds to a checked report the module of the statement, as the real
    check reports it: the first module the command loads."""
    report = lean_audit.parse_report(output)
    if (report is None or report.get('status') != lean_audit.CHECKED or
            lean_audit.STATEMENT_MODULE in report):
        return output
    report[lean_audit.STATEMENT_MODULE] = fake_repo.statement_module(command)
    return lean_audit.REPORT_PREFIX + json.dumps(report)


class FakeLean:
    """Stands in for ``lake``: records commands and replays canned output.

    ``check_output`` is the output of every check, or a dict from the
    checked theorem to its output. A run for several targets answers each
    of them so (``fake_lean.one_by_one``), unless ``group`` gives the exit
    code and the output of every such run. ``commands`` holds the commands
    as the audit gave them, and ``checks`` the check of each target that
    was answered, as a command for it alone.
    """

    def __init__(self,
                 check_output: str | dict[str, str],
                 build_code: int = 0,
                 check_code: int = 0,
                 failing_builds: frozenset[str] = frozenset(),
                 group: tuple[int, str] | None = None):
        self.check_output = check_output
        self.build_code = build_code
        self.check_code = check_code
        self.failing_builds = failing_builds
        self.group = group
        self.commands = []
        self.checks = []

    def __call__(self, command, cwd):
        self.commands.append(list(command))
        if self.group is not None and lean_audit.GROUP_FLAG in command:
            return self.group
        return fake_lean.one_by_one(self._answer)(command, cwd)

    def _answer(self, command, cwd):
        del cwd  # Unused.
        if command[:2] == ['lake', 'build']:
            failing = sorted(self.failing_builds.intersection(command[2:]))
            if failing:
                return 1, f'{" and ".join(failing)} failed'
            return self.build_code, 'build log'
        self.checks.append(list(command))
        output = self.check_output
        if isinstance(output, dict):
            output = output[fake_repo.checked_theorem(command)]
        return self.check_code, _with_statement_module(output, command)


class _ToyDomainTestCase(unittest.TestCase):
    """A domain ``toy`` with one manifest target, and how to audit it."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        (self.root / 'lean').mkdir()
        (self.root / 'registry').mkdir()
        pack = self.root / 'domains' / 'toy'
        pack.mkdir(parents=True)
        (pack / 'domain.json').write_text(
            json.dumps({
                'name': 'toy',
                'title': 'Toy',
                'lean_module': 'LoopGT.Domains.Toy',
                'result_classes': ['property'],
                'targets': [{
                    'theorem': _THEOREM,
                    'statement': _STATEMENT
                }],
            }))
        (self.root / 'FROZEN').write_text('domains/toy/domain.json\n')
        freeze.lock(self.root)
        self.domain = domains.load(self.root, 'toy')

    def _audit(self, fake: FakeLean) -> lean_audit.TargetResult:
        results = lean_audit.audit(self.root, self.domain, runner=fake)
        self.assertEqual(len(results), 1)
        return results[0]

    def _axioms_output(self, *axioms: str) -> str:
        return fake_repo.checked_output(*axioms)


class LeanAuditTest(_ToyDomainTestCase):
    """Audit outcomes for each kind of Lean output."""

    def test_audit_standard_axioms_is_proved(self):
        fake = FakeLean(self._axioms_output('propext', 'Classical.choice'))
        result = self._audit(fake)
        self.assertEqual(result.status, lean_audit.PROVED)
        self.assertEqual(result.axioms, ('propext', 'Classical.choice'))
        self.assertEqual(result.literature_axioms, ())
        self.assertEqual(fake.commands,
                         [['lake', 'build', 'LoopGT.Domains.Toy'],
                          _check(_THEOREM, _STATEMENT, 'LoopGT.Domains.Toy')])

    def test_the_check_program_ships_with_the_core(self):
        self.assertTrue(lean_audit.CHECK_PROGRAM.is_file())
        self.assertEqual(lean_audit.CHECK_PROGRAM.parent,
                         pathlib.Path(lean_audit.__file__).resolve().parent)

    def test_audit_no_axioms_is_proved(self):
        fake = FakeLean(self._axioms_output())
        self.assertEqual(self._audit(fake).status, lean_audit.PROVED)

    def test_audit_sorry_is_reported(self):
        fake = FakeLean(self._axioms_output('sorryAx'))
        self.assertEqual(self._audit(fake).status, lean_audit.SORRY)

    def test_audit_custom_axiom_is_forbidden(self):
        fake = FakeLean(self._axioms_output('propext', 'LoopGT.Toy.cheat'))
        self.assertEqual(self._audit(fake).status, lean_audit.FORBIDDEN_AXIOMS)

    def test_audit_native_decide_is_forbidden(self):
        fake = FakeLean(self._axioms_output('Lean.ofReduceBool'))
        self.assertEqual(self._audit(fake).status, lean_audit.FORBIDDEN_AXIOMS)

    def test_audit_statement_mismatch_keeps_the_reason(self):
        fake = FakeLean(_mismatch('the type of main is not Stmt_main'))
        result = self._audit(fake)
        self.assertEqual(result.status, lean_audit.STATEMENT_MISMATCH)
        self.assertEqual(result.log, 'the type of main is not Stmt_main')

    def test_audit_build_failure_stops_before_targets(self):
        fake = FakeLean('', build_code=1)
        result = self._audit(fake)
        self.assertEqual(result.status, lean_audit.BUILD_FAILED)
        self.assertEqual(len(fake.commands), 1)

    def _registry_output(self, name: str, module: str) -> str:
        axioms = [{
            'name': 'propext',
            'module': 'Init.Core'
        }, {
            'name': name,
            'module': module
        }]
        report = {'status': 'checked', 'axioms': axioms}
        return lean_audit.REPORT_PREFIX + json.dumps(report)

    def test_audit_approved_literature_axiom_gives_l3(self):
        registry = {
            'axioms': [{
                'name': 'LoopGT.Registry.brouwer',
                'approved_by': 'human'
            }, {
                'name': 'LoopGT.Registry.pending',
                'approved_by': ''
            }]
        }
        (self.root / 'registry' / 'literature_axioms.json').write_text(
            json.dumps(registry))
        brouwer = self.root / 'lean' / 'LoopGT' / 'Registry' / 'Brouwer.lean'
        brouwer.parent.mkdir(parents=True)
        brouwer.write_text('module\n')
        (self.root / 'FROZEN').write_text('domains/toy/domain.json\n'
                                          'lean/LoopGT/Registry/\n')
        freeze.lock(self.root)
        fake = FakeLean(
            self._registry_output('LoopGT.Registry.brouwer',
                                  'LoopGT.Registry.Brouwer'))
        result = self._audit(fake)
        self.assertEqual(result.status, lean_audit.PROVED)
        self.assertEqual(result.axioms, ('propext', 'LoopGT.Registry.brouwer'))
        self.assertEqual(result.literature_axioms, ('LoopGT.Registry.brouwer',))
        fake = FakeLean(
            self._registry_output('LoopGT.Registry.pending',
                                  'LoopGT.Registry.Brouwer'))
        self.assertEqual(self._audit(fake).status, lean_audit.FORBIDDEN_AXIOMS)

    def test_an_approved_axiom_counts_only_from_a_frozen_file(self):
        (self.root / 'registry' / 'literature_axioms.json').write_text(
            json.dumps({
                'axioms': [{
                    'name': 'LoopGT.Registry.brouwer',
                    'approved_by': 'human'
                }]
            }))
        fake = FakeLean(
            self._registry_output('LoopGT.Registry.brouwer',
                                  'LoopGT.Domains.Toy.Claims.Cheat.Proof'))
        result = self._audit(fake)
        self.assertEqual(result.status, lean_audit.FORBIDDEN_AXIOMS)

    def test_audit_refuses_to_run_when_frozen_file_changed(self):
        manifest = self.root / 'domains' / 'toy' / 'domain.json'
        manifest.write_text(manifest.read_text() + '\n')
        fake = FakeLean(self._axioms_output('propext'))
        with self.assertRaises(lean_audit.FrozenFilesChangedError):
            lean_audit.audit(self.root, self.domain, runner=fake)
        self.assertEqual(fake.commands, [])

    def test_audit_only_filters_targets(self):
        fake = FakeLean(self._axioms_output('propext'))
        results = lean_audit.audit(self.root,
                                   self.domain,
                                   only='other',
                                   runner=fake)
        self.assertEqual(results, [])
        self.assertFalse(lean_audit.all_proved(results))

    def test_manifest_target_check_imports_the_statements(self):
        domain_module = 'LoopGT.Domains.Toy'
        fake = FakeLean(self._axioms_output('propext'))
        self._audit(fake)
        self.assertEqual(fake.checks,
                         [_check(_THEOREM, _STATEMENT, domain_module)])
        statements = self.root.joinpath('lean', 'LoopGT', 'Domains', 'Toy',
                                        'Statements.lean')
        statements.parent.mkdir(parents=True)
        statements.write_text('module\n', encoding='utf-8')
        fake = FakeLean(self._axioms_output('propext'))
        self.assertEqual(self._audit(fake).status, lean_audit.PROVED)
        self.assertEqual(fake.checks, [
            _check(_THEOREM, _STATEMENT, f'{domain_module}.Statements',
                   domain_module)
        ])


class ChallengeBuildTest(_ToyDomainTestCase):
    """The audit of a domain builds its challenges, which nothing imports."""

    _MODULE = 'LoopGT.Domains.Toy.Challenges.WorstRatio'

    def setUp(self):
        super().setUp()
        # Without a calibration, a challenge only builds.
        fake_repo.write_challenge(
            self.root, record=fake_repo.challenge_record(calibrated=False))

    def test_a_challenge_that_builds_adds_nothing(self):
        fake = FakeLean(fake_repo.checked_output('propext'))
        results = lean_audit.audit(self.root, self.domain, runner=fake)
        self.assertEqual([result.theorem for result in results], [_THEOREM])
        self.assertIn(['lake', 'build', self._MODULE], fake.commands)

    def test_a_challenge_that_does_not_build_fails_alone(self):
        fake = FakeLean(fake_repo.checked_output('propext'),
                        failing_builds=frozenset({self._MODULE}))
        results = lean_audit.audit(self.root, self.domain, runner=fake)
        self.assertEqual(
            [(result.theorem, result.status) for result in results],
            [(_THEOREM, lean_audit.PROVED),
             (self._MODULE, lean_audit.BUILD_FAILED)])
        self.assertIn(f'{self._MODULE} failed', results[1].log)
        self.assertFalse(lean_audit.all_proved(results))

    def test_a_challenge_without_its_lean_file_fails(self):
        (self.root /
         'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean').unlink()
        fake = FakeLean(fake_repo.checked_output('propext'))
        results = lean_audit.audit(self.root, self.domain, runner=fake)
        self.assertEqual(results[-1].theorem, self._MODULE)
        self.assertIn('is missing', results[-1].log)
        self.assertNotIn(['lake', 'build', self._MODULE], fake.commands)

    def test_only_builds_no_challenge(self):
        fake = FakeLean(fake_repo.checked_output('propext'),
                        failing_builds=frozenset({self._MODULE}))
        results = lean_audit.audit(self.root,
                                   self.domain,
                                   only='main',
                                   runner=fake)
        self.assertTrue(lean_audit.all_proved(results))
        self.assertNotIn(['lake', 'build', self._MODULE], fake.commands)


class CalibrationAuditTest(_ToyDomainTestCase):
    """A challenge's calibration, audited like the Setup's targets."""

    _UNIT = 'toy@worst_ratio'
    _STATEMENTS = 'LoopGT.Domains.Toy.Challenges.WorstRatio.Calibration'
    _PROOFS = f'{_STATEMENTS}.Proof'
    _SPACE = 'LoopGT.Toy.Challenges.WorstRatio.Calibration'

    def setUp(self):
        super().setUp()
        fake_repo.write_challenge(self.root)

    def test_each_target_is_checked_against_its_sealed_statement(self):
        fake = FakeLean(fake_repo.checked_output('propext'))
        results = lean_audit.audit(self.root, self.domain, runner=fake)
        self.assertEqual(
            [(result.theorem, result.status) for result in results],
            [(_THEOREM, lean_audit.PROVED),
             (f'{self._SPACE}.lowerMonotone', lean_audit.PROVED),
             (f'{self._SPACE}.notTheMisreading', lean_audit.PROVED)])
        self.assertIn(['lake', 'build', self._PROOFS], fake.commands)
        # Checked for vacuity, with the statements and the proofs loaded.
        self.assertIn(
            _check_claim(f'{self._SPACE}.lowerMonotone',
                         f'{self._SPACE}.Stmt_lowerMonotone', self._STATEMENTS,
                         self._PROOFS), fake.checks)

    def test_a_statement_from_another_module_is_a_mismatch(self):
        output = fake_repo.checked_output('propext')
        report = lean_audit.parse_report(output)
        report[lean_audit.STATEMENT_MODULE] = self._PROOFS
        fake = FakeLean(lean_audit.REPORT_PREFIX + json.dumps(report))
        results = lean_audit.audit(self.root,
                                   self.domain,
                                   runner=fake,
                                   unit=self._UNIT)
        self.assertEqual({result.status for result in results},
                         {lean_audit.STATEMENT_MISMATCH})
        self.assertIn(f'not in {self._STATEMENTS}', results[0].log)

    def test_a_unit_audits_its_calibration_alone_and_builds_no_challenge(self):
        fake = FakeLean(fake_repo.checked_output('propext'))
        results = lean_audit.audit(self.root,
                                   self.domain,
                                   runner=fake,
                                   unit=self._UNIT)
        self.assertEqual(len(results), 2)
        self.assertNotIn(
            ['lake', 'build', 'LoopGT.Domains.Toy.Challenges.WorstRatio'],
            fake.commands)

    def test_proofs_that_do_not_build_fail_their_targets(self):
        fake = FakeLean(fake_repo.checked_output('propext'),
                        failing_builds=frozenset({self._PROOFS}))
        results = lean_audit.audit(self.root,
                                   self.domain,
                                   runner=fake,
                                   unit=self._UNIT)
        self.assertEqual({result.status for result in results},
                         {lean_audit.BUILD_FAILED})

    def test_a_challenge_file_that_cannot_be_read_fails(self):
        (self.root / 'domains/toy/challenges/worst_ratio.json').write_text('{')
        fake = FakeLean(fake_repo.checked_output('propext'))
        results = lean_audit.audit(self.root, self.domain, runner=fake)
        self.assertIn(('domains/toy/challenges/worst_ratio.json',
                       lean_audit.BUILD_FAILED),
                      [(result.theorem, result.status) for result in results])

    def test_a_calibration_file_that_cannot_be_read_fails(self):
        name = 'domains/toy/challenges/worst_ratio/calibration.json'
        (self.root / name).write_text('{')
        fake = FakeLean(fake_repo.checked_output('propext'))
        for unit in (None, self._UNIT):
            with self.subTest(unit=unit):
                results = lean_audit.audit(self.root,
                                           self.domain,
                                           runner=fake,
                                           unit=unit)
                self.assertIn(
                    (name, lean_audit.BUILD_FAILED),
                    [(result.theorem, result.status) for result in results])

    def test_a_json_file_that_lists_a_calibration_fails(self):
        # As challenges listed it before the migration of the seals: no
        # audit reads that list any more.
        name = 'domains/toy/challenges/worst_ratio.json'
        listed = self.root / 'domains/toy/challenges/worst_ratio/'
        targets = json.loads((listed / 'calibration.json').read_text())
        (listed / 'calibration.json').unlink()
        (self.root / name).write_text(
            json.dumps({
                **json.loads((self.root / name).read_text()), 'calibration':
                    targets['targets']
            }))
        fake = FakeLean(fake_repo.checked_output('propext'))
        results = lean_audit.audit(self.root,
                                   self.domain,
                                   runner=fake,
                                   unit=self._UNIT)
        self.assertEqual(
            [(result.theorem, result.status) for result in results],
            [(name, lean_audit.BUILD_FAILED)])

    def test_a_claim_in_another_module_is_a_mismatch_too(self):
        fake_repo.write_claim(self.root)
        raw = json.loads(
            (self.root / 'domains/toy/claims/better_bound.json').read_text())
        output = fake_repo.checked_output('propext')
        report = lean_audit.parse_report(output)
        report[lean_audit.STATEMENT_MODULE] = 'LoopGT.Domains.Toy.Lemmas'
        fake = FakeLean(lean_audit.REPORT_PREFIX + json.dumps(report))
        results = lean_audit.audit(self.root,
                                   domains.load(self.root, 'toy'),
                                   runner=fake,
                                   only=raw['theorem'])
        self.assertEqual([result.status for result in results],
                         [lean_audit.STATEMENT_MISMATCH])


class GroupAuditTest(_ToyDomainTestCase):
    """Targets that load the same modules are checked by one run."""

    _UNIT = 'toy@worst_ratio'
    _STATEMENTS = 'LoopGT.Domains.Toy.Challenges.WorstRatio.Calibration'
    _PROOFS = f'{_STATEMENTS}.Proof'
    _SPACE = 'LoopGT.Toy.Challenges.WorstRatio.Calibration'

    def setUp(self):
        super().setUp()
        fake_repo.write_challenge(self.root)

    def _audit_unit(self, fake: FakeLean) -> list[str]:
        results = lean_audit.audit(self.root,
                                   self.domain,
                                   runner=fake,
                                   unit=self._UNIT)
        self.assertEqual(
            [result.theorem for result in results],
            [f'{self._SPACE}.lowerMonotone', f'{self._SPACE}.notTheMisreading'])
        return [result.status for result in results]

    def _runs(self, fake: FakeLean, several: bool) -> list[list[str]]:
        """The runs of the program, for several targets or for one."""
        return [
            command for command in fake.commands
            if str(lean_audit.CHECK_PROGRAM) in command and
            (lean_audit.GROUP_FLAG in command) == several
        ]

    def test_one_run_checks_the_targets_of_a_calibration(self):
        fake = FakeLean(fake_repo.checked_output('propext'))
        self.assertEqual(self._audit_unit(fake),
                         [lean_audit.PROVED, lean_audit.PROVED])
        self.assertEqual(self._runs(fake, several=True), [[
            'lake', 'env', 'lean', '--run',
            str(lean_audit.CHECK_PROGRAM), '--group', '--claim',
            f'{self._SPACE}.lowerMonotone', f'{self._SPACE}.Stmt_lowerMonotone',
            '--claim', f'{self._SPACE}.notTheMisreading',
            f'{self._SPACE}.Stmt_notTheMisreading', '--modules',
            self._STATEMENTS, self._PROOFS
        ]])
        self.assertEqual(self._runs(fake, several=False), [])

    def test_the_proofs_of_a_calibration_are_built_once(self):
        fake = FakeLean(fake_repo.checked_output('propext'))
        self._audit_unit(fake)
        self.assertEqual(fake.commands.count(['lake', 'build', self._PROOFS]),
                         1)

    def test_each_target_gets_its_own_report(self):
        fake = FakeLean({
            f'{self._SPACE}.lowerMonotone':
                fake_repo.checked_output('propext'),
            f'{self._SPACE}.notTheMisreading':
                fake_repo.checked_output('sorryAx', module='Init.Prelude')
        })
        self.assertEqual(self._audit_unit(fake),
                         [lean_audit.PROVED, lean_audit.SORRY])
        self.assertEqual(self._runs(fake, several=False), [])

    def test_a_run_that_fails_has_each_target_checked_alone(self):
        fake = FakeLean(fake_repo.checked_output('propext'),
                        group=(1, 'the run was killed'))
        self.assertEqual(self._audit_unit(fake),
                         [lean_audit.PROVED, lean_audit.PROVED])
        self.assertEqual(len(self._runs(fake, several=True)), 1)
        self.assertEqual(len(self._runs(fake, several=False)), 2)

    def test_a_target_that_the_run_does_not_settle_is_checked_alone(self):
        # The run ended after the line that names the second target.
        output = '\n'.join([
            f'{lean_audit.TARGET_PREFIX}0',
            _with_statement_module(fake_repo.checked_output('propext'),
                                   _check('t', 's', self._STATEMENTS)),
            f'{lean_audit.TARGET_PREFIX}1'
        ])
        fake = FakeLean(fake_repo.checked_output('sorryAx',
                                                 module='Init.Prelude'),
                        group=(0, output))
        self.assertEqual(self._audit_unit(fake),
                         [lean_audit.PROVED, lean_audit.SORRY])
        self.assertEqual(self._runs(fake, several=False), [
            _check_claim(f'{self._SPACE}.notTheMisreading',
                         f'{self._SPACE}.Stmt_notTheMisreading',
                         self._STATEMENTS, self._PROOFS)
        ])

    def test_a_report_that_settles_nothing_has_its_target_checked_alone(self):
        output = '\n'.join([
            f'{lean_audit.TARGET_PREFIX}0',
            lean_audit.REPORT_PREFIX + json.dumps({'status': 'checked'}),
            f'{lean_audit.TARGET_PREFIX}1',
            lean_audit.REPORT_PREFIX + json.dumps({'status': 'unknown'})
        ])
        fake = FakeLean(fake_repo.checked_output('propext'), group=(0, output))
        self.assertEqual(self._audit_unit(fake),
                         [lean_audit.PROVED, lean_audit.PROVED])
        self.assertEqual(len(self._runs(fake, several=False)), 2)

    def test_a_target_alone_is_checked_as_before(self):
        fake = FakeLean(fake_repo.checked_output('propext'))
        results = lean_audit.audit(self.root,
                                   self.domain,
                                   runner=fake,
                                   only='lowerMonotone')
        self.assertTrue(lean_audit.all_proved(results))
        self.assertEqual(self._runs(fake, several=True), [])
        self.assertEqual(len(self._runs(fake, several=False)), 1)


class JobsTest(_ToyDomainTestCase):
    """Several runs of the check at the same time."""

    _SPACE = 'LoopGT.Toy.Challenges.WorstRatio.Calibration'
    _PROOFS = 'LoopGT.Domains.Toy.Challenges.WorstRatio.Calibration.Proof'

    def setUp(self):
        super().setUp()
        # The Setup's target is checked alone and the calibration's two
        # targets by one run: two runs of the program.
        fake_repo.write_challenge(self.root)

    def _audit_with(self, fake, jobs: int) -> list[tuple[str, str]]:
        results = lean_audit.audit(self.root,
                                   self.domain,
                                   runner=fake,
                                   jobs=jobs)
        return [(result.theorem, result.status) for result in results]

    def test_the_results_keep_the_order_of_the_targets(self):
        outputs = {
            _THEOREM:
                fake_repo.checked_output('propext'),
            f'{self._SPACE}.lowerMonotone':
                fake_repo.checked_output('sorryAx', module='Init.Prelude'),
            f'{self._SPACE}.notTheMisreading':
                fake_repo.checked_output('propext')
        }
        expected = [(_THEOREM, lean_audit.PROVED),
                    (f'{self._SPACE}.lowerMonotone', lean_audit.SORRY),
                    (f'{self._SPACE}.notTheMisreading', lean_audit.PROVED)]
        for jobs in (1, 2, 8):
            with self.subTest(jobs=jobs):
                self.assertEqual(self._audit_with(FakeLean(outputs), jobs),
                                 expected)

    def test_the_builds_end_before_the_first_check(self):
        fake = FakeLean(fake_repo.checked_output('propext'))
        self._audit_with(fake, 2)
        first_check = min(index for index, command in enumerate(fake.commands)
                          if str(lean_audit.CHECK_PROGRAM) in command)
        self.assertLess(fake.commands.index(['lake', 'build', self._PROOFS]),
                        first_check)

    def test_two_jobs_run_two_checks_at_the_same_time(self):
        fake = FakeLean(fake_repo.checked_output('propext'))
        # Each check waits for the other one: neither ends unless both run.
        together = threading.Barrier(2, timeout=60)

        def runner(command, cwd):
            if str(lean_audit.CHECK_PROGRAM) in command:
                together.wait()
            return fake(command, cwd)

        self.assertEqual({status for _, status in self._audit_with(runner, 2)},
                         {lean_audit.PROVED})

    def test_one_job_runs_the_checks_one_after_the_other(self):
        fake = FakeLean(fake_repo.checked_output('propext'))
        running = []

        def runner(command, cwd):
            running.append(command)
            self.assertEqual(len(running), 1)
            try:
                return fake(command, cwd)
            finally:
                running.pop()

        self.assertEqual({status for _, status in self._audit_with(runner, 1)},
                         {lean_audit.PROVED})


class ParseGroupTest(unittest.TestCase):
    """The reading of the output of a run for several targets."""

    _REPORT = lean_audit.REPORT_PREFIX + '{"status": "checked"}'

    def _lines(self, *lines: str) -> str:
        return '\n'.join(lines)

    def _target(self, index: int) -> str:
        return f'{lean_audit.TARGET_PREFIX}{index}'

    def test_each_target_has_the_report_after_its_line(self):
        output = self._lines(
            'a warning', self._target(0), self._REPORT, 'noise',
            self._target(1),
            lean_audit.REPORT_PREFIX + '{"status": "mismatch"}')
        self.assertEqual(lean_audit.parse_group(output, 2), [{
            'status': 'checked'
        }, {
            'status': 'mismatch'
        }])

    def test_a_target_without_exactly_one_report_has_none(self):
        output = self._lines(self._target(0), self._REPORT, self._REPORT,
                             self._target(1), self._target(2), self._REPORT)
        self.assertEqual(lean_audit.parse_group(output, 3),
                         [None, None, {
                             'status': 'checked'
                         }])

    def test_targets_that_the_output_does_not_reach_have_none(self):
        output = self._lines(self._target(0), self._REPORT)
        self.assertEqual(lean_audit.parse_group(output, 3), [{
            'status': 'checked'
        }, None, None])

    def test_a_report_that_is_no_object_is_none(self):
        output = self._lines(self._target(0), lean_audit.REPORT_PREFIX + '[1]')
        self.assertEqual(lean_audit.parse_group(output, 1), [None])

    def test_lines_out_of_order_void_every_report(self):
        for lines in (
            (self._target(1), self._REPORT, self._target(0), self._REPORT),
            (self._target(0), self._REPORT, self._target(0), self._REPORT),
            (self._REPORT, self._target(0), self._REPORT),
            (self._target(0), self._REPORT, self._target(1), self._REPORT,
             self._target(2), self._REPORT),
            (f'{self._target(0)} ', self._REPORT),
        ):
            with self.subTest(lines=lines):
                self.assertEqual(lean_audit.parse_group(self._lines(*lines), 2),
                                 [None, None])


class ReportTest(_ToyDomainTestCase):
    """Only one well-formed report line from the check program counts."""

    def test_audit_missing_report_is_build_failed(self):
        fake = FakeLean('no report here')
        self.assertEqual(self._audit(fake).status, lean_audit.BUILD_FAILED)

    def test_audit_failed_program_is_build_failed(self):
        fake = FakeLean(self._axioms_output(), check_code=1)
        self.assertEqual(self._audit(fake).status, lean_audit.BUILD_FAILED)

    def test_a_second_report_line_fails_the_check(self):
        spoof = self._axioms_output()
        fake = FakeLean(f'{spoof}\n{self._axioms_output("sorryAx")}')
        result = self._audit(fake)
        self.assertEqual(result.status, lean_audit.BUILD_FAILED)
        self.assertIn(spoof, result.log)

    def test_only_a_line_that_starts_with_the_prefix_is_a_report(self):
        embedded = f'warning: {self._axioms_output()}'
        fake = FakeLean(embedded)
        self.assertEqual(self._audit(fake).status, lean_audit.BUILD_FAILED)
        fake = FakeLean(f'{embedded}\n{self._axioms_output("sorryAx")}')
        self.assertEqual(self._audit(fake).status, lean_audit.SORRY)

    def test_malformed_reports_are_build_failed(self):
        prefix = lean_audit.REPORT_PREFIX
        for output in (f'{prefix}not json', f'{prefix}[]',
                       prefix + json.dumps({'status': 'proved'}),
                       prefix + json.dumps({'status': 'checked'}),
                       prefix + json.dumps({
                           'status': 'checked',
                           'axioms': ['propext']
                       })):
            with self.subTest(output=output):
                self.assertEqual(
                    self._audit(FakeLean(output)).status,
                    lean_audit.BUILD_FAILED)


class ClaimAuditTest(_ToyDomainTestCase):
    """Claims: where their proofs are built and what the check loads."""

    def _add_claim(self, own_proof: bool) -> None:
        """Adds the claim better_bound, with or without Proof.lean."""
        claims = self.root / 'domains' / 'toy' / 'claims'
        claims.mkdir()
        (claims / 'better_bound.json').write_text(
            json.dumps({
                'theorem': _CLAIM_THEOREM,
                'statement': _CLAIM_STATEMENT
            }))
        lean_claims = self.root.joinpath('lean', 'LoopGT', 'Domains', 'Toy',
                                         'Claims')
        names = ['BetterBound.lean']
        if own_proof:
            names.append('BetterBound/Proof.lean')
        for name in names:
            (lean_claims / name).parent.mkdir(parents=True, exist_ok=True)
            (lean_claims / name).write_text('module\n')
        self.domain = domains.load(self.root, 'toy')

    def _all_proved(self) -> dict[str, str]:
        return {
            theorem: self._axioms_output('propext')
            for theorem in (_THEOREM, _CLAIM_THEOREM)
        }

    def test_claim_with_its_own_proof_is_built_and_checked_alone(self):
        self._add_claim(own_proof=True)
        fake = FakeLean(self._all_proved())
        results = lean_audit.audit(self.root, self.domain, runner=fake)
        self.assertEqual(
            [(result.theorem, result.status) for result in results],
            [(_THEOREM, lean_audit.PROVED),
             (_CLAIM_THEOREM, lean_audit.PROVED)])
        builds = [command for command in fake.commands if 'build' in command]
        self.assertEqual(builds, [['lake', 'build', 'LoopGT.Domains.Toy'],
                                  ['lake', 'build', _PROOF_MODULE]])
        self.assertEqual(fake.checks, [
            _check(_THEOREM, _STATEMENT, 'LoopGT.Domains.Toy'),
            _check_claim(_CLAIM_THEOREM, _CLAIM_STATEMENT, _CLAIM_MODULE,
                         _PROOF_MODULE)
        ])

    def test_failed_claim_build_fails_that_claim_alone(self):
        self._add_claim(own_proof=True)
        fake = FakeLean(self._all_proved(),
                        failing_builds=frozenset({_PROOF_MODULE}))
        results = lean_audit.audit(self.root, self.domain, runner=fake)
        self.assertEqual(
            [(result.theorem, result.status) for result in results],
            [(_THEOREM, lean_audit.PROVED),
             (_CLAIM_THEOREM, lean_audit.BUILD_FAILED)])
        self.assertIn(f'{_PROOF_MODULE} failed', results[1].log)
        self.assertEqual(len(fake.checks), 1)

    def test_claim_without_its_own_proof_is_checked_in_the_domain(self):
        self._add_claim(own_proof=False)
        fake = FakeLean(self._all_proved())
        results = lean_audit.audit(self.root, self.domain, runner=fake)
        self.assertTrue(lean_audit.all_proved(results))
        self.assertNotIn(['lake', 'build', _PROOF_MODULE], fake.commands)
        self.assertEqual(
            fake.checks[1],
            _check_claim(_CLAIM_THEOREM, _CLAIM_STATEMENT, _CLAIM_MODULE,
                         'LoopGT.Domains.Toy'))

    def test_a_statement_that_could_hold_vacuously_is_reported(self):
        self._add_claim(own_proof=True)
        output = self._all_proved()
        output[_CLAIM_THEOREM] = lean_audit.REPORT_PREFIX + json.dumps({
            'status': 'vacuous',
            'reason': 'LoopGT.Bounded holds vacuously'
        })
        results = lean_audit.audit(self.root,
                                   self.domain,
                                   runner=FakeLean(output))
        self.assertEqual(
            [(result.theorem, result.status, result.log) for result in results],
            [(_THEOREM, lean_audit.PROVED, ''),
             (_CLAIM_THEOREM, lean_audit.VACUOUS,
              'LoopGT.Bounded holds vacuously')])

    def test_a_solution_is_not_checked_for_vacuity(self):
        # Its statement is its challenge's, which the challenge's review
        # judged.
        self._add_claim(own_proof=True)
        claim = self.root / 'domains' / 'toy' / 'claims' / 'better_bound.json'
        claim.write_text(
            json.dumps({
                'theorem': _CLAIM_THEOREM,
                'statement': _CLAIM_STATEMENT,
                'challenge': 'worst_ratio',
                'side': 'lower',
                'value': '3/2'
            }))
        self.domain = domains.load(self.root, 'toy')
        fake = FakeLean(self._all_proved())
        lean_audit.audit(self.root, self.domain, runner=fake)
        self.assertNotIn(lean_audit.CLAIM_FLAG, fake.checks[1])
        self.assertTrue(
            lean_audit.guarded(
                self.root, domains.Target('T.x', 'T.Stmt_x',
                                          unit='toy:missing')))
        self.assertFalse(
            lean_audit.guarded(self.root, domains.Target('T.x', 'T.Stmt_x')))

    def test_only_audits_a_claim_after_the_domain_builds(self):
        self._add_claim(own_proof=True)
        fake = FakeLean(self._all_proved(),
                        failing_builds=frozenset({'LoopGT.Domains.Toy'}))
        results = lean_audit.audit(self.root,
                                   self.domain,
                                   only='betterBound',
                                   runner=fake)
        self.assertEqual(
            [(result.theorem, result.status) for result in results],
            [('', lean_audit.BUILD_FAILED)])
        self.assertEqual(len(fake.commands), 1)
        fake = FakeLean(self._all_proved())
        results = lean_audit.audit(self.root,
                                   self.domain,
                                   only='betterBound',
                                   runner=fake)
        self.assertEqual(
            [(result.theorem, result.status) for result in results],
            [(_CLAIM_THEOREM, lean_audit.PROVED)])

    def test_a_statement_must_be_a_name(self):
        claims = self.root / 'domains' / 'toy' / 'claims'
        claims.mkdir()
        claim = claims / 'better_bound.json'
        for statement in (f'¬ {_CLAIM_STATEMENT}', f'({_CLAIM_STATEMENT})',
                          f'{_CLAIM_STATEMENT} ∧ True', 'LoopGT..Stmt',
                          'LoopGT.Toy.', '«LoopGT».Stmt'):
            with self.subTest(statement=statement):
                claim.write_text(
                    json.dumps({
                        'theorem': _CLAIM_THEOREM,
                        'statement': statement
                    }))
                with self.assertRaisesRegex(domains.DomainError,
                                            'is not a Lean declaration name'):
                    domains.load(self.root, 'toy')
        claim.unlink()
        manifest = self.root / 'domains' / 'toy' / 'domain.json'
        raw = json.loads(manifest.read_text())
        raw['targets'][0]['statement'] = f'¬ {_STATEMENT}'
        manifest.write_text(json.dumps(raw))
        with self.assertRaisesRegex(domains.DomainError,
                                    'is not a Lean declaration name'):
            domains.load(self.root, 'toy')


class RunSubprocessTest(unittest.TestCase):
    """The default runner."""

    def test_it_returns_the_exit_code_and_the_output(self):
        code, output = lean_audit.run_subprocess(
            ['sh', '-c', 'echo out; echo err >&2; exit 3'], pathlib.Path('.'))
        self.assertEqual(code, 3)
        self.assertIn('out', output)
        self.assertIn('err', output)

    def test_a_command_that_runs_too_long_is_killed_with_its_children(self):
        with tempfile.TemporaryDirectory() as folder:
            marker = pathlib.Path(folder) / 'marker'
            code, output = lean_audit.run_subprocess(
                ['sh', '-c', f'(sleep 2; touch {marker}) & wait'],
                pathlib.Path(folder),
                timeout=0.5)
            time.sleep(3)
            self.assertEqual(code, 1)
            self.assertIn('did not finish within', output)
            self.assertFalse(marker.exists())


if __name__ == '__main__':
    unittest.main()
