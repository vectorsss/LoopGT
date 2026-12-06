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
# A statement of 2 ** _DAG conjuncts that Lean stores in a few kilobytes,
# since its two halves are one term: more than the check's budget reads.
_DAG = 21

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
    'iff': ('def Stmt_iff : Prop := Holds fam never (fun _ => False) '
            '↔ True', '⟨fun _ => trivial, fun _ _ _ h => h.elim⟩', True),
    # A Witness beside its predicate in a conjunction inside the statement,
    # where that conjunction's holding makes the statement true.
    'implies_guarded': ('def Stmt_implies_guarded : Prop := True → '
                        '(Witness fam small ∧ Bounded fam small zero zero)',
                        f'fun _ => {_GUARDED_PROOF}', True),
    'hypothesis_def': ('def hyp : Prop := True\n'
                       'def Stmt_hypothesis_def : Prop := hyp → '
                       '(Witness fam small ∧ Bounded fam small zero zero)',
                       f'fun _ => {_GUARDED_PROOF}', True),
    'wrapped': ('def inner : Prop := '
                'Witness fam small ∧ Bounded fam small zero zero\n'
                'def Stmt_wrapped : Prop := True → inner',
                f'fun _ => {_GUARDED_PROOF}', True),
    'under_exists': ('def Stmt_under_exists : Prop := ∃ n : Nat, n = 0 ∧ '
                     'Witness fam small ∧ Bounded fam small zero zero',
                     '⟨0, rfl, ⟨0, trivial, Nat.zero_le 3⟩, '
                     'fun _ _ _ => Nat.le_refl 0⟩', True),
    'parametric': ('def Stmt_parametric : Prop := ∀ n : Nat, n = n → '
                   '(Witness fam (fun k => k ≤ n) ∧ '
                   'Holds fam (fun k => k ≤ n) (fun _ => True))',
                   'fun n _ => ⟨⟨0, trivial, Nat.zero_le n⟩, '
                   'fun _ _ _ => trivial⟩', True),
    # The check does not judge whether a hypothesis can hold.
    'vacuous_premise':
        ('def Stmt_vacuous_premise : Prop := False → '
         '(Witness fam never ∧ Holds fam never (fun _ => False))',
         'fun h => h.elim', True),
    # Still vacuous: the Witness is not beside the predicate in a conjunction
    # whose holding makes the statement true.
    'or_unguarded':
        ('def Stmt_or_unguarded : Prop := '
         '(Witness fam small ∧ True) ∨ Holds fam small (fun _ => True)',
         'Or.inl ⟨⟨0, trivial, Nat.zero_le 3⟩, trivial⟩', True),
    'negated_chain':
        ('def Stmt_negated_chain : Prop := '
         '¬ (Witness fam small ∧ ¬ Holds fam never (fun _ => False))',
         'fun ⟨_, h⟩ => h (fun _ _ hc => hc.elim)', True),
    'iff_chain':
        ('def Stmt_iff_chain : Prop := '
         '(Witness fam small ∧ Holds fam small (fun _ => True)) ↔ True',
         '⟨fun _ => trivial, fun _ => ⟨⟨0, trivial, Nat.zero_le 3⟩, '
         'fun _ _ _ => trivial⟩⟩', True),
    'implied_witness': ('def Stmt_implied_witness : Prop := '
                        '(True → Witness fam small) ∧ '
                        'Holds fam small (fun _ => True)',
                        '⟨fun _ => ⟨0, trivial, Nat.zero_le 3⟩, '
                        'fun _ _ _ => trivial⟩', True),
    'witness_or':
        ('def Stmt_witness_or : Prop := '
         '(Witness fam small ∨ False) ∧ Holds fam small (fun _ => True)',
         '⟨Or.inl ⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ => trivial⟩', True),
    'cross_binder': ('def Stmt_cross_binder : Prop := ∀ x : Nat, '
                     'Witness fam (fun k => k ≤ x) ∧ ∀ y : Nat, '
                     'Holds fam (fun k => k ≤ y) (fun _ => True)',
                     'fun x => ⟨⟨0, trivial, Nat.zero_le x⟩, '
                     'fun _ _ _ _ => trivial⟩', True),
    'other_binder': ('def Stmt_other_binder : Prop := ∀ x y : Nat, '
                     'Witness fam (fun k => k ≤ x) ∧ '
                     'Holds fam (fun k => k ≤ y) (fun _ => True)',
                     'fun x _ => ⟨⟨0, trivial, Nat.zero_le x⟩, '
                     'fun _ _ _ => trivial⟩', True),
    'nested_mismatch':
        ('def Stmt_nested_mismatch : Prop := True → '
         '(Witness fam (fun _ => True) ∧ '
         'Holds fam small (fun _ => True))',
         'fun _ => ⟨⟨0, trivial, trivial⟩, fun _ _ _ => trivial⟩', True),
    'double_neg_chain':
        ('def Stmt_double_neg_chain : Prop := ¬ ¬ (Witness fam small '
         '∧ Holds fam small (fun _ => True))',
         'fun h => h ⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ => '
         'trivial⟩', True),
    'inherited_guard':
        ('def Stmt_inherited_guard : Prop := Witness fam small ∧ '
         '(True → Holds fam small (fun _ => True))',
         '⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ _ => trivial⟩', True),
    'lowers_guarded':
        ('def Stmt_lowers_guarded : Prop := Witness fam small ∧ '
         'LowersUpperBound fam small (fun _ b => b < 0) 0 1',
         '⟨⟨0, trivial, Nat.zero_le 3⟩, Nat.zero_lt_one, fun _ _ _ h '
         '=> Nat.lt_irrefl 0 h⟩', True),
    'stmt_iff': ('def P : fam.Inst → Prop := fun n => n ≤ 100\n'
                 'def stmt : Prop := Witness fam small ∧ Holds fam small P\n'
                 'def Stmt_stmt_iff : Prop := stmt ↔ (Witness fam small ∧ ∀ '
                 'n, fam.valid n → small n → P n)',
                 '⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩', True),
    'empty_binder': ('def Stmt_empty_binder : Prop := ∀ _ : Empty, Witness fam '
                     'never ∧ Holds fam never (fun _ => False)',
                     'fun e => nomatch e', True),
    'witness_arg_nested':
        ('def Stmt_witness_arg_nested : Prop := True → (Witness fam '
         '(fun _ => Holds fam never (fun _ => False)) ∧ True)',
         'fun _ => ⟨⟨0, trivial, fun _ _ h => h.elim⟩, trivial⟩', True),
    'witness_arg_top':
        ('def Stmt_witness_arg_top : Prop := Witness fam (fun _ => '
         'Holds fam never (fun _ => False))',
         '⟨0, trivial, fun _ _ h => h.elim⟩', True),
    'guarded_arg_nested':
        ('def Stmt_guarded_arg_nested : Prop := True → (Witness fam '
         'small ∧ Holds fam small (fun _ => Holds fam never (fun _ => '
         'False)))',
         'fun _ => ⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ _ _ h => '
         'h.elim⟩', True),
    'guarded_arg_top':
        ('def Stmt_guarded_arg_top : Prop := Witness fam small ∧ '
         'Holds fam small (fun _ => Holds fam never (fun _ => False))',
         '⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ _ _ h => h.elim⟩', True),
    'le_inst_nested':
        ('def weirdLE : LE Nat := ⟨fun _ _ => Holds fam never (fun _ '
         '=> False)⟩\n'
         'def Stmt_le_inst_nested : Prop := True → (Witness fam small '
         '∧ @Bounded Nat weirdLE fam small zero zero)',
         'fun _ => ⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ _ _ h => '
         'h.elim⟩', True),
    'weaker_new_nested':
        ('def Stmt_weaker_new_nested : Prop := True → (Witness fam '
         'small ∧ Weaker fam (fun _ => Holds fam never (fun _ => '
         'False)) small)',
         'fun _ => ⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ _ _ h => '
         'h.elim⟩', True),
    'witness_family_nested':
        ('def Stmt_witness_family_nested : Prop := True → (Witness '
         '(⟨Nat, fun _ => Holds fam never (fun _ => False)⟩ : Family) '
         '(fun _ => True) ∧ True)',
         'fun _ => ⟨⟨0, fun _ _ h => h.elim, trivial⟩, trivial⟩', True),
    'fvar_head_def':
        ('def app2 (f : Prop → Prop) (x : Prop) : Prop := f x\n'
         'def Stmt_fvar_head_def : Prop := ∀ f : Prop → Prop, f = id '
         '→ (True ∧ app2 f (Holds fam never (fun _ => False)))',
         'fun f hf => ⟨trivial, by subst hf; exact fun _ _ h => '
         'h.elim⟩', True),
    'fvar_head_direct':
        ('def Stmt_fvar_head_direct : Prop := ∀ f : Prop → Prop, f = '
         'id → f (Holds fam never (fun _ => False))',
         'fun f hf => by subst hf; exact fun _ _ h => h.elim', True),
    'proj_head_nested':
        ('structure Wrap where\n'
         '  f : Prop → Prop\n'
         'def w : Wrap := ⟨id⟩\n'
         'def Stmt_proj_head_nested : Prop := True → (True ∧ w.f '
         '(Holds fam never (fun _ => False)))',
         'fun _ => ⟨trivial, fun _ _ h => h.elim⟩', True),
    'let_fn_head': ('def Stmt_let_fn_head : Prop := let g : Prop → Prop := id; '
                    'True ∧ g (Holds fam never (fun _ => False))',
                    '⟨trivial, fun _ _ h => h.elim⟩', True),
    'inductive_leaf': ('inductive Sneaky : Prop where\n'
                       '  | mk : Holds fam never (fun _ => False) → Sneaky\n'
                       'def Stmt_inductive_leaf : Prop := Sneaky',
                       'Sneaky.mk (fun _ _ h => h.elim)', True),
    'structure_field': ('structure Box where\n'
                        '  h : Holds fam never (fun _ => False)\n'
                        'def Stmt_structure_field : Prop := Nonempty Box',
                        '⟨⟨fun _ _ h => h.elim⟩⟩', True),
    'universe_levels':
        ('def F.{u} : Family := ⟨Nat, fun _ => ¬ ∀ (α : Sort u) (a b '
         ': α), a = b⟩\n'
         'def D.{u} : Prop := Witness F.{u} (fun _ => True) ∧ Holds '
         'F.{0} (fun _ => True) (fun _ => False)\n'
         'def Stmt_universe_levels : Prop := D.{0} ∨ D.{1}',
         'Or.inr ⟨⟨(0 : Nat), fun h => Bool.noConfusion (h Bool true '
         'false), trivial⟩, fun _ hv _ => hv (fun _ _ _ => rfl)⟩', True),
    'partial_universal':
        ('def Stmt_partial_universal : Prop := ∀ f : (fam.Inst → Nat) '
         '→ (fam.Inst → Nat) → Prop, f = @Bounded Nat _ fam never → f '
         'zero zero', 'fun f hf => by subst hf; exact fun _ _ h => h.elim', True
        ),
    'mdata_lib_arg':
        ('def AllP (p : Nat → Prop) : Prop := ∀ n, p n\n'
         'def Stmt_mdata_lib_arg : Prop := AllP (fun _ => no_index '
         '(Holds fam never (fun _ => False)))', 'fun _ => fun _ _ h => h.elim',
         True),
    'mdata_guarded_arg':
        ('def Stmt_mdata_guarded_arg : Prop := Witness fam small ∧ '
         'Holds fam small (fun _ => no_index (Holds fam never (fun _ '
         '=> False)))',
         '⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ _ _ h => h.elim⟩', True),
    'nested_beta_refutation':
        ('def Stmt_nested_beta_refutation : Prop := ¬ ((fun r : Prop '
         '=> r) ((fun r : Prop => r) (Bounded fam small (fun n => n) '
         'zero)))',
         'fun h => Nat.not_succ_le_zero 0 (h 1 trivial (by decide : 1 '
         '≤ 3))', True),
    'data_domain':
        ('def Feasible : Prop := Holds fam never (fun _ => False)\n'
         'theorem feasible : Feasible := fun _ _ h => h.elim\n'
         'def Profile : Type := Feasible → Nat\n'
         'def Stmt_data_domain : Prop := ¬ ∀ x y : Profile, x '
         'feasible = y feasible',
         'fun h => Nat.zero_ne_one (h (fun _ => 0) (fun _ => 1))', True),
    'opaque_field': ('opaque cap : Nat\n'
                     'structure Net where\n'
                     '  n : Nat\n'
                     '  ok : n ≤ cap + n\n'
                     'def Stmt_opaque_field : Prop := ∃ x : Net, x.n = 0',
                     '⟨⟨0, Nat.le_add_left 0 cap⟩, rfl⟩', True),
    'long_head': ('def Stmt_long_head : Prop :=\n'
                  '  (fun (p : Prop) => p) ((fun (p : Prop) => p) ((fun (p : '
                  'Prop) => p) ((fun (g0 : Prop → Prop) => (fun (g1 : Prop → '
                  'Prop) => (fun (g2 : Prop → Prop) => (fun (g3 : Prop → Prop) '
                  '=> (fun (g4 : Prop → Prop) => (fun (g5 : Prop → Prop) => '
                  '(fun (g6 : Prop → Prop) => (fun (g7 : Prop → Prop) => (fun '
                  '(g8 : Prop → Prop) => (fun (g9 : Prop → Prop) => (fun (g10 '
                  ': Prop → Prop) => g10 (Holds fam never (fun _ => False))) '
                  '(fun x => g9 (g9 x))) (fun x => g8 (g8 x))) (fun x => g7 '
                  '(g7 x))) (fun x => g6 (g6 x))) (fun x => g5 (g5 x))) (fun x '
                  '=> g4 (g4 x))) (fun x => g3 (g3 x))) (fun x => g2 (g2 x))) '
                  '(fun x => g1 (g1 x))) (fun x => g0 (g0 x))) (fun x => '
                  'no_index (x)))))', 'fun _ _ h => h.elim', True),
    'let_hypothesis':
        ('def Stmt_let_hypothesis : Prop := (let k := 3; Holds fam '
         '(fun n => n ≤ k) (fun _ => True)) → True', 'fun _ => trivial', True),
    'opaque_value':
        ('structure Result where\n'
         '  claim : Prop\n'
         '  proof : claim\n'
         'opaque result : Result := ⟨Holds fam never (fun _ => '
         'False), fun _ _ h => h.elim⟩\n'
         'def Stmt_opaque_value : Prop := result.claim', 'result.proof', True),
    'named_witness':
        ('def lowCond : LoopGT.Condition fam := fun n => n ≤ 3\n'
         'def Stmt_named_witness : Prop := Witness fam lowCond ∧\n'
         '  Holds fam (fun n => n ≤ 3) (fun _ => True)',
         '⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ => trivial⟩', True),
    'witness_by_value':
        ('def Stmt_witness_by_value : Prop := Witness fam (fun n => n ≤ 3) ∧\n'
         '  Holds fam (fun n => n ≤ 2 + 1) (fun _ => True)',
         '⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ => trivial⟩', True),
    'let_witness':
        ('def nonempty : Prop := let F := fam; Witness F small\n'
         'def Stmt_let_witness : Prop :=\n'
         '  nonempty ∧ Holds fam small (fun _ => True)',
         '⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ => trivial⟩', True),
    'let_named_hypothesis':
        ('def Stmt_let_named_hypothesis : Prop :=\n'
         '  let H := Holds fam never (fun _ => False); H → True',
         'fun _ => trivial', True),
    'budget_dag':
        ('theorem dup {P : Prop} (p : P) : P ∧ P := ⟨p, p⟩\n'
         'def Stmt_budget_dag : Prop := by\n'
         '  refine (?g : Prop → Prop) ' + '(?g ' * (_DAG - 1) +
         '(Witness fam small)' + ')' * (_DAG - 1) + '\n'
         '  exact fun x => x ∧ x', 'by\n  unfold Stmt_budget_dag\n  exact ' +
         'dup (' * _DAG + '(⟨0, trivial, Nat.zero_le 3⟩ : Witness fam small)' +
         ')' * _DAG, True),
    'copies': ('theorem dup {P : Prop} (p : P) : P ∧ P := ⟨p, p⟩\n'
               'def e (a b : Nat) : Prop := by\n'
               '  refine (?g : Prop → Prop) ' + '(?g ' * 19 + '(a = b)' +
               ')' * 19 + '\n'
               '  exact fun x => ∀ _ : Nat, x → x\n'
               'def Stmt_copies : Prop := by\n'
               '  refine (?g : Prop → Prop) ' + '(?g ' * 18 +
               '(Witness fam (fun n => e n n))' + ')' * 18 + '\n'
               '  exact fun x => x ∧ x',
               'by\n  unfold Stmt_copies\n  exact ' + 'dup (' * 19 +
               '(⟨0, trivial, fun _ h => h⟩ : Witness fam (fun n => e n n))' +
               ')' * 19, True),
    'eta_after_beta':
        ('def Stmt_eta_after_beta : Prop :=\n'
         '  Witness fam (fun n => (fun g : Nat → Prop => g n) (Nat.le 0)) ∧\n'
         '    Holds fam (Nat.le 0) (fun _ => True)',
         '⟨⟨0, trivial, Nat.le.refl⟩, fun _ _ _ => trivial⟩', True),
    'sw_guarded': (
        'def tiny : LoopGT.Condition fam := fun n => n ≤ 1\n'
        'def Stmt_sw_guarded : Prop := Witness fam small ∧ Witness fam tiny ∧\n'
        '  Holds fam small (fun n => n ≤ 3) ∧ StrictlyWeaker fam small tiny',
        '⟨⟨0, trivial, Nat.zero_le 3⟩, ⟨0, trivial, Nat.zero_le 1⟩,\n'
        '  fun _ _ h => h, fun _ _ h => Nat.le_trans h (by decide),\n'
        '  2, trivial, by show 2 ≤ 3; decide, by show ¬ 2 ≤ 1; decide⟩', True),
    'sw_bare':
        ('def tiny : LoopGT.Condition fam := fun n => n ≤ 1\n'
         'def Stmt_sw_bare : Prop := Witness fam small ∧\n'
         '  Holds fam small (fun n => n ≤ 3) ∧ StrictlyWeaker fam small tiny',
         '⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ h => h,\n'
         '  fun _ _ h => Nat.le_trans h (by decide),\n'
         '  2, trivial, by show 2 ≤ 3; decide, by show ¬ 2 ≤ 1; decide⟩', True),
    'sw_never':
        ('def Stmt_sw_never : Prop := Witness fam small ∧\n'
         '  Holds fam small (fun n => n ≤ 3) ∧ StrictlyWeaker fam small never',
         '⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ h => h, fun _ _ h => h.elim,\n'
         '  0, trivial, Nat.zero_le 3, id⟩', True),
    'sw_refutation':
        ('def tiny : LoopGT.Condition fam := fun n => n ≤ 1\n'
         'def Stmt_sw_refutation : Prop := ¬ StrictlyWeaker fam tiny small',
         'fun h => absurd (h.1 2 trivial (show 2 ≤ 3 by decide))\n'
         '  (show ¬ 2 ≤ 1 by decide)', True),
    'sw_hypothesis': ('def tiny : LoopGT.Condition fam := fun n => n ≤ 1\n'
                      'def Stmt_sw_hypothesis : Prop :=\n'
                      '  StrictlyWeaker fam small tiny → Witness fam small',
                      'fun _ => ⟨0, trivial, show 0 ≤ 3 by decide⟩', True),
    'sw_in_property':
        ('def tiny : LoopGT.Condition fam := fun n => n ≤ 1\n'
         'def Stmt_sw_in_property : Prop := Witness fam small ∧\n'
         '  Holds fam small (fun _ => StrictlyWeaker fam small tiny)',
         '⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ =>\n'
         '  ⟨fun _ _ h => Nat.le_trans h (by decide),\n'
         '    2, trivial, by show 2 ≤ 3; decide, by show ¬ 2 ≤ 1; decide⟩⟩',
         True),
}

# A claim whose module declares its own Witness and Holds instead of the Core's.
_FAKE_CORE = '''module

@[expose] public section

namespace LoopGT

structure Family where
  Inst : Type
  valid : Inst → Prop

def Holds (F : Family) (cond : F.Inst → Prop) (P : F.Inst → Prop) : Prop :=
  ∀ i, F.valid i → cond i → P i

def Witness (F : Family) (P : F.Inst → Prop) : Prop := True

end LoopGT

namespace LoopGT.Toy.FakeCore

open LoopGT

def fam : Family := ⟨Nat, fun _ => True⟩

def Stmt_fake_core : Prop :=
  Witness fam (fun _ => False) ∧ Holds fam (fun _ => False) (fun _ => False)

end LoopGT.Toy.FakeCore
'''

_FAKE_CORE_PROOF = '''module

public import LoopGT.Domains.Toy.Claims.FakeCore

public section

namespace LoopGT.Toy.FakeCore

theorem fake_core : Stmt_fake_core := ⟨trivial, fun _ _ h => h.elim⟩

end LoopGT.Toy.FakeCore
'''

# A claim that names an approved axiom of the registry in an argument.
_AXIOM_VALUE = '''module

public import LoopGT.Domains.Toy.Model
public import LoopGT.Registry.Fact

@[expose] public section

namespace LoopGT.Toy.AxiomValue

open LoopGT LoopGT.Toy.Model

def Stmt_axiom_value : Prop := Witness fam small ∧
  Holds fam small (fun _ => LoopGT.Registry.fact = LoopGT.Registry.fact)

end LoopGT.Toy.AxiomValue
'''

_AXIOM_VALUE_PROOF = '''module

public import LoopGT.Domains.Toy.Claims.AxiomValue

public section

namespace LoopGT.Toy.AxiomValue

open LoopGT LoopGT.Toy.Model

theorem axiom_value : Stmt_axiom_value := ⟨⟨0, trivial, Nat.zero_le 3⟩, fun _ _ _ => rfl⟩

end LoopGT.Toy.AxiomValue
'''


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
    'LoopGT/Domains/Toy/Claims/FakeCore.lean':
        _FAKE_CORE,
    'LoopGT/Domains/Toy/Claims/FakeCore/Proof.lean':
        _FAKE_CORE_PROOF,
    'LoopGT/Domains/Toy/Claims/AxiomValue.lean':
        _AXIOM_VALUE,
    'LoopGT/Domains/Toy/Claims/AxiomValue/Proof.lean':
        _AXIOM_VALUE_PROOF,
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
        for claim in ('hidden', 'clash', 'spoofed', 'fake_core', 'axiom_value',
                      *_VACUITY):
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

    def test_a_witness_beside_its_predicate_inside_the_statement_counts(self):
        for claim in ('implies_guarded', 'hypothesis_def', 'wrapped',
                      'under_exists', 'parametric', 'iff_chain',
                      'double_neg_chain', 'inherited_guard', 'lowers_guarded',
                      'stmt_iff', 'nested_beta_refutation', 'opaque_field',
                      'let_hypothesis', 'axiom_value', 'named_witness',
                      'let_witness', 'let_named_hypothesis', 'eta_after_beta',
                      'sw_guarded', 'sw_refutation', 'sw_hypothesis'):
            with self.subTest(claim=claim):
                self._assert_status(claim, lean_audit.PROVED)

    def test_what_the_check_leaves_to_the_review_passes(self):
        # As False → 1 = 2 passes, whether a hypothesis can hold is the
        # review's to judge (AuditCheck.lean, module docstring); and a
        # solution's statement is its challenge's, which its review judged.
        for claim in ('vacuous_premise', 'empty_binder', 'bare_solution'):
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
            ('or_unguarded', 'could make the statement true'),
            ('negated_chain', 'could make the statement true'),
            ('implied_witness', 'LoopGT.Holds holds vacuously'),
            ('witness_or', 'LoopGT.Holds holds vacuously'),
            ('cross_binder', 'could make the statement true'),
            ('other_binder', 'could make the statement true'),
            ('nested_mismatch', 'could make the statement true'),
            ('witness_arg_nested', 'could make the statement true'),
            ('witness_arg_top', 'could make the statement true'),
            ('guarded_arg_nested', 'could make the statement true'),
            ('guarded_arg_top', 'could make the statement true'),
            ('le_inst_nested', 'could make the statement true'),
            ('weaker_new_nested', 'could make the statement true'),
            ('witness_family_nested', 'could make the statement true'),
            ('fvar_head_def', 'could make the statement true'),
            ('fvar_head_direct', 'could make the statement true'),
            ('proj_head_nested', 'could make the statement true'),
            ('let_fn_head', 'could make the statement true'),
            ('inductive_leaf', 'could make the statement true'),
            ('structure_field', 'could make the statement true'),
            ('universe_levels', 'could make the statement true'),
            ('partial_universal', 'could make the statement true'),
            ('mdata_lib_arg', 'could make the statement true'),
            ('mdata_guarded_arg', 'could make the statement true'),
            ('data_domain', 'could make the statement true'),
            ('long_head', 'could make the statement true'),
            ('opaque_value', 'could make the statement true'),
            ('witness_by_value', 'LoopGT.Holds holds vacuously'),
            ('budget_dag', 'ran out of its budget'),
            ('copies', 'ran out of its budget'),
            ('sw_bare', 'LoopGT.StrictlyWeaker holds vacuously'),
            ('sw_never', 'LoopGT.StrictlyWeaker holds vacuously'),
            ('sw_in_property', 'LoopGT.StrictlyWeaker holds vacuously'),
        ):
            with self.subTest(claim=claim):
                self._assert_status(claim, lean_audit.VACUOUS)
                self.assertIn(words, self.results[claim].log)

    def test_the_predicates_must_be_the_cores(self):
        self._assert_status('fake_core', lean_audit.STATEMENT_MISMATCH)
        self.assertIn('is not the one of LoopGT.Core',
                      self.results['fake_core'].log)


if __name__ == '__main__':
    unittest.main()
