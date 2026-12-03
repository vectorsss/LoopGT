module

public import LoopGT.Domains.PollutionShapley.Statements

/-!
# Domain `pollution_shapley`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`.
Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley

/-- A game with three players, `ρ = δ = γ = π = 1`, `ē_i = 10` and `S^0 = 0`. It is valid,
and its emissions are interior: `n π / (γ (ρ + δ)) = 3 / 2 ≤ 10`. -/
noncomputable def exampleGame : Game where
  numPlayers := 3
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := fun _ => 10
  initialStock := 0

theorem exampleGame_valid : exampleGame.Valid where
  numPlayers_pos := by norm_num [exampleGame]
  discountRate_pos := by norm_num [exampleGame]
  absorptionRate_pos := by norm_num [exampleGame]
  costCoeff_pos := by norm_num [exampleGame]
  damageCoeff_pos := by norm_num [exampleGame]
  maxEmission_nonneg := fun _ => show (0 : ℝ) ≤ 10 by norm_num
  initialStock_nonneg := by norm_num [exampleGame]

theorem exampleGame_numPlayers : exampleGame.numPlayers = 3 := rfl

theorem exampleGame_interior : exampleGame.InteriorEmissions := fun _ =>
  show (3 : ℝ) * 1 / (1 * (1 + 1)) ≤ 10 by norm_num

theorem familyNonempty : Stmt_nonempty :=
  ⟨exampleGame, exampleGame_valid, trivial⟩

theorem grandCoalition : Stmt_grandCoalition := by
  sorry

theorem cooperativeStock : Stmt_cooperativeStock := by
  sorry

theorem nashEquilibrium : Stmt_nashEquilibrium := by
  sorry

theorem coalitionValue : Stmt_coalitionValue := by
  sorry

theorem shapleyThreePlayers : Stmt_shapleyThreePlayers := by
  sorry

theorem idpThreePlayers : Stmt_idpThreePlayers := by
  sorry

theorem timeConsistentIDP : Stmt_timeConsistentIDP := by
  sorry

theorem convexGame : Stmt_convexGame := by
  sorry

end LoopGT.PollutionShapley
