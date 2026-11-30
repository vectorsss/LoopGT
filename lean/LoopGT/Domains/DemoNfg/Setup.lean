module

public import LoopGT.Core

/-!
# Demo domain: finite two-player normal-form games

Definitions only. This file is the specification of the demo domain. It is
frozen after the human review in `domains/demo_nfg/setup_review.md`.

The demo exists to exercise the pipeline end to end. It uses core Lean only,
so it builds without Mathlib.
-/

@[expose] public section

namespace LoopGT.DemoNfg

/-- A two-player game in which the row player has `m` actions, the column player has `n`
actions, and payoffs are integers. -/
structure Bimatrix (m n : Nat) where
  /-- Payoff of the row player at the action pair `(i, j)`. -/
  rowPayoff : Fin m → Fin n → Int
  /-- Payoff of the column player at the action pair `(i, j)`. -/
  colPayoff : Fin m → Fin n → Int

/-- `(i, j)` is a pure Nash equilibrium: neither player gains by a unilateral deviation. -/
def IsPureNash {m n : Nat} (G : Bimatrix m n) (i : Fin m) (j : Fin n) : Prop :=
  (∀ i' : Fin m, G.rowPayoff i' j ≤ G.rowPayoff i j) ∧
    (∀ j' : Fin n, G.colPayoff i j' ≤ G.colPayoff i j)

/-- The prisoner's dilemma. Action `0` is "cooperate" and action `1` is "defect". -/
def prisonersDilemma : Bimatrix 2 2 where
  rowPayoff := fun i j =>
    if i = 0 then (if j = 0 then -1 else -3) else (if j = 0 then 0 else -2)
  colPayoff := fun i j =>
    if j = 0 then (if i = 0 then -1 else -3) else (if i = 0 then 0 else -2)

/-- Matching pennies. The row player wins when the actions match. -/
def matchingPennies : Bimatrix 2 2 where
  rowPayoff := fun i j => if i = j then 1 else -1
  colPayoff := fun i j => if i = j then -1 else 1

/-- The demo family: all two-by-two games, with no standing assumptions. -/
def family : LoopGT.Family where
  Inst := Bimatrix 2 2
  valid := fun _ => True

end LoopGT.DemoNfg
