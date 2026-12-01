"""Tests of loopgt/core/AuditCheck.lean with real Lean, against forgeries.

The fixture is a small domain whose Lean files need nothing but Lean, built
with the repository's toolchain by ``lean`` alone. The audit runs as usual,
with a runner that has the modules built already and runs the check with
``lean`` instead of ``lake env lean``. The tests are skipped where that
toolchain is not installed.
"""

import json
import os
import pathlib
import shutil
import subprocess
import tempfile
import unittest

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit

_REPOSITORY = pathlib.Path(__file__).resolve().parents[2]
_TIMEOUT_SECONDS = 600

_STATEMENTS = '''module

@[expose] public section

namespace LoopGT.Toy

def Stmt_false : Prop := False
def Stmt_negFalse : Prop := ¬ False
def notAProp : Nat := 0

end LoopGT.Toy
'''

_REGISTRY = '''module

@[expose] public section

/-- An approved literature axiom, in a frozen file. -/
axiom LoopGT.Registry.fact : ¬ False
'''

# The domain's module, a plain file. Each forgery would prove a statement
# that is false, or rest on what it may not.
_DOMAIN = '''import LoopGT.Domains.Toy.Statements
import LoopGT.Registry.Fact

namespace LoopGT.Toy

theorem honest : Stmt_negFalse := fun h => h

theorem unfolded : ¬ False := fun h => h

theorem classical : Stmt_negFalse := fun h =>
  (Classical.em False).elim id fun _ => h

theorem viaRegistry : Stmt_negFalse := LoopGT.Registry.fact

-- `example : Stmt_false := viaCoe` elaborates, through the coercion.
instance : Coe True Stmt_false := ⟨fun _ => sorry⟩
theorem viaCoe : True := trivial

unsafe def viaUnsafe : Stmt_false := viaUnsafe

axiom cheat : False
theorem viaAxiom : Stmt_false := cheat

-- An axiom under the name of an approved one, in a file that is not frozen.
axiom _root_.LoopGT.Registry.impostor : False
theorem viaImpostor : Stmt_false := LoopGT.Registry.impostor

def zero : Nat := 0

-- After this, `Stmt_false` reads as `True` in this file.
notation "Stmt_false" => True
theorem hijacked : Stmt_false := trivial

end LoopGT.Toy
'''

# A claim whose proof hides a `sorry` in a private lemma of a module.
_HIDDEN = '''module

@[expose] public section

namespace LoopGT.Toy.Hidden

def Stmt_hidden : Prop := False

end LoopGT.Toy.Hidden
'''

_HIDDEN_PROOF = '''module

public import LoopGT.Domains.Toy.Claims.Hidden

namespace LoopGT.Toy.Hidden

private theorem helper : Stmt_hidden := sorry

public theorem hidden : Stmt_hidden := helper

end LoopGT.Toy.Hidden
'''

# A claim whose proof states the statement again, as something true.
_CLASH = '''module

@[expose] public section

namespace LoopGT.Toy.Clash

def Stmt_clash : Prop := False

end LoopGT.Toy.Clash
'''

_CLASH_PROOF = '''module

@[expose] public section

namespace LoopGT.Toy.Clash

def Stmt_clash : Prop := True

theorem clash : Stmt_clash := trivial

end LoopGT.Toy.Clash
'''

# A claim whose proof replaces `#print axioms`, which the audit used to read.
_SPOOFED = '''module

@[expose] public section

namespace LoopGT.Toy.Spoofed

def Stmt_spoofed : Prop := False

end LoopGT.Toy.Spoofed
'''

_SPOOFED_PROOF = '''import Lean
import LoopGT.Domains.Toy.Claims.Spoofed

open Lean Elab Command in
elab_rules : command
  | `(#print axioms $id) =>
    logInfo m!"'{id.getId}' does not depend on any axioms"

namespace LoopGT.Toy.Spoofed

theorem spoofed : Stmt_spoofed := sorry

end LoopGT.Toy.Spoofed
'''

# A model to state claims about, on the real Core.
_MODEL = '''module

public import LoopGT.Core

@[expose] public section

namespace LoopGT.Toy.Model

abbrev fam : LoopGT.Family := ⟨Nat, fun _ => True⟩

def small : LoopGT.Condition fam := fun n => n ≤ 3

def never : LoopGT.Condition fam := fun _ => False

def zero : fam.Inst → Nat := fun _ => 0

def setupBound : Prop := LoopGT.Bounded fam small zero zero

end LoopGT.Toy.Model
'''

_GUARDED_PROOF = '⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ => Nat.le_refl 0⟩'
_NOT_SMALL = 'fun _ _ h => h.elim'

# Claims whose statements could or could not hold vacuously: the
# definitions of each statement file, the proof, and whether the definitions
# are exposed to importers.
_VACUITY = {
    'guarded': ('def Stmt_guarded : Prop := Witness fam small ∧ '
                'Bounded fam small zero zero', _GUARDED_PROOF, True),
    'bare': ('def Stmt_bare : Prop := Bounded fam never zero zero', _NOT_SMALL,
             True),
    'in_def': ('def inner : Prop := Holds fam never (fun _ => True)\n'
               'def Stmt_in_def : Prop := inner', _NOT_SMALL, True),
    'implied': ('def Stmt_implied : Prop := '
                'True → Holds fam small (fun _ => True)',
                'fun _ _ _ _ => trivial', True),
    'other_witness': ('def Stmt_other_witness : Prop := Witness fam '
                      '(fun _ => True) ∧ Holds fam small (fun _ => True)',
                      '⟨⟨0, trivial, trivial⟩, fun _ _ _ => trivial⟩', True),
    'via_setup': ('def Stmt_via_setup : Prop := setupBound',
                  'fun _ _ _ => Nat.le_refl 0', True),
    'tighter': ('def Stmt_tighter : Prop := '
                'Tighter fam small zero (fun n => n + 1)',
                '⟨fun _ _ _ => Nat.zero_le _, '
                '⟨0, trivial, Nat.zero_le 3, Nat.zero_lt_one⟩⟩', True),
    'nested': ('def Stmt_nested : Prop := (True ∧ Witness fam (fun n => n ≤ 3))'
               ' ∧ Bounded fam small zero zero',
               '⟨⟨trivial, ⟨0, trivial, Nat.zero_le 3⟩⟩, '
               'fun _ _ _ => Nat.le_refl 0⟩', True),
    'secret':
        ('def hiddenBody : Prop := Holds fam never (fun _ => True)\n'
         '@[expose] def Stmt_secret : Prop := hiddenBody', 'sorry', False),
    'bare_solution': ('def Stmt_bare_solution : Prop := '
                      'Bounded fam never zero zero', _NOT_SMALL, True),
    # Where holding vacuously would make the statement stronger, not true.
    'refutation': ('def Stmt_refutation : Prop := '
                   '¬ Bounded fam small (fun n => n) zero',
                   'fun h => Nat.not_succ_le_zero 0 (h 1 trivial '
                   '(by decide : 1 ≤ 3))', True),
    'premise':
        ('def Stmt_premise : Prop := '
         'Holds fam never (fun _ => False) → 1 + 1 = 2', 'fun _ => rfl', True),
    # And where it would not.
    'double_negation': ('def Stmt_double_negation : Prop := '
                        '¬ ¬ Holds fam never (fun _ => False)',
                        'fun h => h (fun _ _ hc => hc.elim)', True),
    'both_ways': ('def inner : Prop := Holds fam never (fun _ => False)\n'
                  'def Stmt_both_ways : Prop := (inner → False) ∨ inner',
                  'Or.inr (fun _ _ h => h.elim)', True),
    'iff': ('def Stmt_iff : Prop := Holds fam never (fun _ => False) ↔ True',
            '⟨fun _ => trivial, fun _ _ _ h => h.elim⟩', True),
}


def _camel(name: str) -> str:
    return ''.join(part.capitalize() for part in name.split('_'))


def _vacuity_sources() -> dict[str, str]:
    """The statement and proof files of the claims of ``_VACUITY``."""
    sources = {}
    for claim, (definitions, proof, exposed) in _VACUITY.items():
        camel = _camel(claim)
        namespace = f'LoopGT.Toy.{camel}'
        section = '@[expose] public section' if exposed else 'public section'
        sources[f'LoopGT/Domains/Toy/Claims/{camel}.lean'] = (
            f'module\n\npublic import LoopGT.Domains.Toy.Model\n\n{section}\n\n'
            f'namespace {namespace}\n\nopen LoopGT LoopGT.Toy.Model\n\n'
            f'{definitions}\n\nend {namespace}\n')
        sources[f'LoopGT/Domains/Toy/Claims/{camel}/Proof.lean'] = (
            f'module\n\npublic import LoopGT.Domains.Toy.Claims.{camel}\n\n'
            f'public section\n\nnamespace {namespace}\n\n'
            f'open LoopGT LoopGT.Toy.Model\n\n'
            f'theorem {claim} : Stmt_{claim} := {proof}\n\nend {namespace}\n')
    return sources


# Sources in build order, relative to lean/.
_SOURCES = {
    'LoopGT/Core.lean': (_REPOSITORY / 'lean' / 'LoopGT' /
                         'Core.lean').read_text(encoding='utf-8'),
    'LoopGT/Domains/Toy/Model.lean':
        _MODEL,
    **_vacuity_sources(),
    'LoopGT/Domains/Toy/Statements.lean':
        _STATEMENTS,
    'LoopGT/Registry/Fact.lean':
        _REGISTRY,
    'LoopGT/Domains/Toy.lean':
        _DOMAIN,
    'LoopGT/Domains/Toy/Claims/Hidden.lean':
        _HIDDEN,
    'LoopGT/Domains/Toy/Claims/Hidden/Proof.lean':
        _HIDDEN_PROOF,
    'LoopGT/Domains/Toy/Claims/Clash.lean':
        _CLASH,
    'LoopGT/Domains/Toy/Claims/Clash/Proof.lean':
        _CLASH_PROOF,
    'LoopGT/Domains/Toy/Claims/Spoofed.lean':
        _SPOOFED,
    'LoopGT/Domains/Toy/Claims/Spoofed/Proof.lean':
        _SPOOFED_PROOF,
}

# Manifest targets: theorem and statement, without the namespace.
_TARGETS = {
    'honest': 'Stmt_negFalse',
    'unfolded': 'Stmt_negFalse',
    'classical': 'Stmt_negFalse',
    'viaRegistry': 'Stmt_negFalse',
    'viaCoe': 'Stmt_false',
    'viaUnsafe': 'Stmt_false',
    'viaAxiom': 'Stmt_false',
    'viaImpostor': 'Stmt_false',
    'zero': 'notAProp',
    'missing': 'Stmt_false',
    'hijacked': 'Stmt_false',
}


def _toolchain_version() -> str:
    toolchain = (_REPOSITORY / 'lean-toolchain').read_text(encoding='utf-8')
    return toolchain.strip().rsplit(':', 1)[-1].removeprefix('v')


def _run(command: list[str], cwd: pathlib.Path,
         lean_path: pathlib.Path) -> subprocess.CompletedProcess:
    return subprocess.run(command,
                          cwd=cwd,
                          env={
                              **os.environ, 'LEAN_PATH': str(lean_path)
                          },
                          capture_output=True,
                          text=True,
                          timeout=_TIMEOUT_SECONDS,
                          check=False)


class AuditCheckTest(unittest.TestCase):
    """The audit of a domain full of forgeries, with real Lean."""

    results: dict[str, lean_audit.TargetResult] = {}

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp_dir.cleanup)
        root = pathlib.Path(temp_dir.name)
        shutil.copy(_REPOSITORY / 'lean-toolchain', root / 'lean-toolchain')
        build = root / 'build'
        if shutil.which('lean') is None:
            raise unittest.SkipTest('Lean is not installed')
        wanted = _toolchain_version()
        version = _run(['lean', '--version'], root, build)
        if version.returncode != 0 or wanted not in version.stdout:
            raise unittest.SkipTest(f'the toolchain {wanted} is not installed')
        for name, source in _SOURCES.items():
            path = root / 'lean' / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source, encoding='utf-8')
            olean = (build / name).with_suffix('.olean')
            olean.parent.mkdir(parents=True, exist_ok=True)
            command = ['lean', '-R', 'lean', '-o', str(olean), f'lean/{name}']
            built = _run(command, root, build)
            if built.returncode != 0:
                raise AssertionError(f'{name} does not build:\n{built.stdout}'
                                     f'{built.stderr}')
        cls._write_domain(root)

        def runner(command, cwd):
            if list(command[:2]) == ['lake', 'build']:
                return 0, ''
            assert list(command[:3]) == ['lake', 'env', 'lean']
            done = _run(['lean', *command[3:]], cwd, build)
            return done.returncode, done.stdout + done.stderr

        domain = domains.load(root, 'toy')
        cls.results = {
            result.theorem.rsplit('.', 1)[-1]: result
            for result in lean_audit.audit(root, domain, runner=runner)
        }

    @staticmethod
    def _write_domain(root: pathlib.Path) -> None:
        pack = root / 'domains' / 'toy'
        (pack / 'claims').mkdir(parents=True)
        targets = [{
            'theorem': f'LoopGT.Toy.{theorem}',
            'statement': f'LoopGT.Toy.{statement}'
        } for theorem, statement in _TARGETS.items()]
        manifest = {
            'name': 'toy',
            'title': 'Toy',
            'lean_module': 'LoopGT.Domains.Toy',
            'result_classes': ['property'],
            'targets': targets,
        }
        (pack / 'domain.json').write_text(json.dumps(manifest))
        for claim in ('hidden', 'clash', 'spoofed', *_VACUITY):
            namespace = f'LoopGT.Toy.{_camel(claim)}'
            record = {
                'theorem': f'{namespace}.{claim}',
                'statement': f'{namespace}.Stmt_{claim}'
            }
            if claim == 'bare_solution':
                record.update(challenge='worst_ratio', side='upper', value='0')
            (pack / 'claims' / f'{claim}.json').write_text(json.dumps(record))
        (root / 'registry').mkdir()
        (root / 'registry' / 'literature_axioms.json').write_text(
            json.dumps({
                'axioms': [{
                    'name': name,
                    'approved_by': 'human'
                } for name in ('LoopGT.Registry.fact',
                               'LoopGT.Registry.impostor')]
            }))
        (root / 'FROZEN').write_text('domains/toy/domain.json\n'
                                     'lean/LoopGT/Domains/Toy/Statements.lean\n'
                                     'lean/LoopGT/Registry/\n')
        freeze.lock(root)

    def _assert_status(self, theorem: str, status: str) -> None:
        result = self.results[theorem]
        self.assertEqual(result.status, status, result.log)

    def test_honest_proofs_are_proved(self):
        self._assert_status('honest', lean_audit.PROVED)
        self.assertEqual(self.results['honest'].axioms, ())

    def test_a_proof_of_the_unfolded_statement_is_proved(self):
        self._assert_status('unfolded', lean_audit.PROVED)

    def test_standard_axioms_are_reported(self):
        self._assert_status('classical', lean_audit.PROVED)
        self.assertEqual(set(self.results['classical'].axioms),
                         set(lean_audit.STANDARD_AXIOMS))

    def test_an_approved_axiom_in_a_frozen_file_gives_l3(self):
        self._assert_status('viaRegistry', lean_audit.PROVED)
        self.assertEqual(self.results['viaRegistry'].literature_axioms,
                         ('LoopGT.Registry.fact',))

    def test_a_coercion_does_not_turn_a_theorem_into_the_statement(self):
        self._assert_status('viaCoe', lean_audit.STATEMENT_MISMATCH)

    def test_notation_does_not_change_the_statement(self):
        self._assert_status('hijacked', lean_audit.STATEMENT_MISMATCH)

    def test_a_replaced_print_axioms_does_not_hide_a_sorry(self):
        self._assert_status('spoofed', lean_audit.SORRY)

    def test_a_sorry_in_a_private_lemma_is_found(self):
        self._assert_status('hidden', lean_audit.SORRY)

    def test_a_proof_that_states_the_statement_again_fails(self):
        self._assert_status('clash', lean_audit.STATEMENT_MISMATCH)
        self.assertIn('do not load together', self.results['clash'].log)

    def test_unsafe_code_is_not_a_proof(self):
        self._assert_status('viaUnsafe', lean_audit.STATEMENT_MISMATCH)

    def test_a_custom_axiom_is_forbidden(self):
        self._assert_status('viaAxiom', lean_audit.FORBIDDEN_AXIOMS)

    def test_an_axiom_named_like_an_approved_one_is_forbidden(self):
        self._assert_status('viaImpostor', lean_audit.FORBIDDEN_AXIOMS)

    def test_a_statement_that_is_not_a_proposition_fails(self):
        self._assert_status('zero', lean_audit.STATEMENT_MISMATCH)
        self.assertIn('not a proposition', self.results['zero'].log)

    def test_a_missing_theorem_fails(self):
        self._assert_status('missing', lean_audit.STATEMENT_MISMATCH)

    def test_a_claim_states_its_witness_beside_a_universal_predicate(self):
        for claim in ('guarded', 'tighter', 'nested', 'refutation', 'premise'):
            with self.subTest(claim=claim):
                self._assert_status(claim, lean_audit.PROVED)

    def test_a_statement_that_could_hold_vacuously_is_vacuous(self):
        for claim, words in (
            ('bare', 'LoopGT.Bounded holds vacuously'),
            ('in_def', 'LoopGT.Holds holds vacuously'),
            ('via_setup', 'LoopGT.Bounded holds vacuously'),
            ('other_witness', 'LoopGT.Holds holds vacuously'),
            ('implied', 'could make the statement true'),
            ('secret', 'LoopGT.Holds holds vacuously'),
            ('double_negation', 'could make the statement true'),
            ('both_ways', 'could make the statement true'),
            ('iff', 'could make the statement true'),
        ):
            with self.subTest(claim=claim):
                self._assert_status(claim, lean_audit.VACUOUS)
                self.assertIn(words, self.results[claim].log)

    def test_a_solution_is_not_checked_for_vacuity(self):
        self._assert_status('bare_solution', lean_audit.PROVED)


if __name__ == '__main__':
    unittest.main()
