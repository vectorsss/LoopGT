"""Tests for loopgt.core.lean_audit, with a fake Lean runner."""

import json
import pathlib
import tempfile
import unittest

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit

_THEOREM = 'LoopGT.Toy.main'
_STATEMENT = 'LoopGT.Toy.Stmt_main'
_CLAIM_THEOREM = 'LoopGT.Toy.BetterBound.betterBound'
_CLAIM_STATEMENT = 'LoopGT.Toy.BetterBound.Stmt_betterBound'
_CLAIM_MODULE = 'LoopGT.Domains.Toy.Claims.BetterBound'
_PROOF_MODULE = f'{_CLAIM_MODULE}.Proof'


class FakeLean:
    """Stands in for ``lake``: records commands and replays canned output."""

    def __init__(self,
                 check_output: str,
                 build_code: int = 0,
                 check_code: int = 0,
                 failing_builds: frozenset[str] = frozenset()):
        self.check_output = check_output
        self.build_code = build_code
        self.check_code = check_code
        self.failing_builds = failing_builds
        self.commands = []
        self.check_file_content = ''
        self.check_files = []

    def __call__(self, command, cwd):
        self.commands.append(list(command))
        if command[:2] == ['lake', 'build']:
            if command[2] in self.failing_builds:
                return 1, f'{command[2]} failed'
            return self.build_code, 'build log'
        self.check_file_content = (cwd / command[-1]).read_text()
        self.check_files.append(self.check_file_content)
        return self.check_code, self.check_output


class LeanAuditTest(unittest.TestCase):
    """Audit outcomes for each kind of Lean output."""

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
        return f"'{_THEOREM}' depends on axioms: [{', '.join(axioms)}]"

    def test_audit_standard_axioms_is_proved(self):
        fake = FakeLean(self._axioms_output('propext', 'Classical.choice'))
        result = self._audit(fake)
        self.assertEqual(result.status, lean_audit.PROVED)
        self.assertEqual(result.literature_axioms, ())
        self.assertEqual(fake.commands[0],
                         ['lake', 'build', 'LoopGT.Domains.Toy'])
        self.assertIn(f'example : {_STATEMENT} := {_THEOREM}',
                      fake.check_file_content)
        self.assertIn('import LoopGT.Domains.Toy', fake.check_file_content)

    def test_audit_no_axioms_is_proved(self):
        fake = FakeLean(f"'{_THEOREM}' does not depend on any axioms")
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

    def test_audit_statement_mismatch(self):
        fake = FakeLean('error: type mismatch', check_code=1)
        self.assertEqual(
            self._audit(fake).status, lean_audit.STATEMENT_MISMATCH)

    def test_audit_missing_axiom_report_is_build_failed(self):
        fake = FakeLean('no report here')
        self.assertEqual(self._audit(fake).status, lean_audit.BUILD_FAILED)

    def test_audit_build_failure_stops_before_targets(self):
        fake = FakeLean('', build_code=1)
        result = self._audit(fake)
        self.assertEqual(result.status, lean_audit.BUILD_FAILED)
        self.assertEqual(len(fake.commands), 1)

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
        fake = FakeLean(
            self._axioms_output('propext', 'LoopGT.Registry.brouwer'))
        result = self._audit(fake)
        self.assertEqual(result.status, lean_audit.PROVED)
        self.assertEqual(result.literature_axioms, ('LoopGT.Registry.brouwer',))
        fake = FakeLean(self._axioms_output('LoopGT.Registry.pending'))
        self.assertEqual(self._audit(fake).status, lean_audit.FORBIDDEN_AXIOMS)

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
        self.assertEqual(
            fake.check_file_content.split('\n\n')[0], f'import {domain_module}')
        statements = self.root.joinpath('lean', 'LoopGT', 'Domains', 'Toy',
                                        'Statements.lean')
        statements.parent.mkdir(parents=True)
        statements.write_text('module\n', encoding='utf-8')
        fake = FakeLean(self._axioms_output('propext'))
        self.assertEqual(self._audit(fake).status, lean_audit.PROVED)
        self.assertEqual(
            fake.check_file_content,
            f'import {domain_module}.Statements\nimport {domain_module}\n\n'
            f'example : {_STATEMENT} := {_THEOREM}\n\n'
            f'#print axioms {_THEOREM}\n')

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

    def _all_proved(self) -> str:
        return '\n'.join(f"'{theorem}' depends on axioms: [propext]"
                         for theorem in (_THEOREM, _CLAIM_THEOREM))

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
        self.assertEqual(
            fake.check_files[1],
            f'import {_CLAIM_MODULE}\nimport {_PROOF_MODULE}\n\n'
            f'example : {_CLAIM_STATEMENT} := {_CLAIM_THEOREM}\n\n'
            f'#print axioms {_CLAIM_THEOREM}\n')
        self.assertEqual(fake.check_files[0].splitlines()[0],
                         'import LoopGT.Domains.Toy')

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
        self.assertEqual(len(fake.check_files), 1)

    def test_claim_without_its_own_proof_is_checked_in_the_domain(self):
        self._add_claim(own_proof=False)
        fake = FakeLean(self._all_proved())
        results = lean_audit.audit(self.root, self.domain, runner=fake)
        self.assertTrue(lean_audit.all_proved(results))
        self.assertNotIn(['lake', 'build', _PROOF_MODULE], fake.commands)
        self.assertEqual(fake.check_files[1].split('\n\n')[0],
                         f'import {_CLAIM_MODULE}\nimport LoopGT.Domains.Toy')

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

    def test_parse_axioms_handles_multiline_lists(self):
        output = f"'{_THEOREM}' depends on axioms: [propext,\n Quot.sound]"
        self.assertEqual(lean_audit.parse_axioms(output, _THEOREM),
                         ['propext', 'Quot.sound'])


if __name__ == '__main__':
    unittest.main()
