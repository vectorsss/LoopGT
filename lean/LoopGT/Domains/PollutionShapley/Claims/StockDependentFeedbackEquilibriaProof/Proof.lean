module

public import LoopGT.Domains.PollutionShapley.Claims.StockDependentFeedbackEquilibriaProof
public import LoopGT.Domains.PollutionShapley.Claims.StockDependentFeedbackEquilibriaProof.Verification
public import LoopGT.Domains.PollutionShapley.Claims.StockDependentFeedbackEquilibriaProof.Path

/-!
# Solution `stock_dependent_feedback_equilibria_proof`: proof

`solution` proves `Stmt_solution`, the answer yes: a valid game has a feedback Nash equilibrium
in locally Lipschitz stationary strategies that depends on the stock.

The game is `game2` of the calibration: two players, `ρ = δ = γ = π = 1`, `ē = (1, 1)`, whose
constant equilibrium is `e^N = (1/2, 1/2)`. In the equilibrium both players play
`strat S = max 0 (min S (1/2))`: the stock itself below `1/2`, the constant `1/2` above. A
player's value is `V(S) = 1/2 + S - S^2/2` for `S ≤ 1/2` and `5/8 + S/2` above, a `C^1` function
that solves the player's Hamilton-Jacobi-Bellman equation against `strat`, and whose minimiser is
`strat` (`Basic.lean`, `hjb`). It is found from the HJB equation of the symmetric game: on
`S ≤ 1/2`, `V'` follows the unstable manifold of its saddle point `(S, V') = (1/2, 1/2)`, and on
`S ≥ 1/2` its stable manifold, `V' = 1/2`; the strategy is continuous where they meet.

The verification theorem (`Verification.lean`, `cost_eq`) shows that a player who follows any
admissible open-loop path `d` while the other plays `strat` pays
`V(S) + ∫_t^∞ e^{-(τ-t)} (d(τ) - strat(Y(τ)))^2 / 2 dτ ≥ V(S)`, with equality along the
equilibrium path, where `d = strat(X)`. The stock path exists from every state
(`Path.lean`, `exists_stockPath`).

Below the stock `1/2`, a unit of emission raises the stock, which makes the other player emit
more: each player emits less there than the constant `1/2`, and nothing at the stock `0`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.StockDependentFeedbackEquilibriaProof

open MeasureTheory Set Real
open LoopGT.PollutionShapley LoopGT.PollutionShapley.Game
open LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria
open LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria.Calibration

/-- `profile` is a feedback Nash equilibrium of `game2` in the challenge's sense. -/
theorem isStationaryFNE_profile : IsStationaryFNE game2 profile := by
  refine ⟨isStrategyProfile_profile, fun S t hS _ => exists_stockPath hS t,
    fun i S t hS _ X hX d Y hY => ?_⟩
  have hXdev : realised game2 profile X =
      deviation game2 profile i (fun τ => strat (X τ)) X := by
    funext j τ
    simp only [realised, deviation, profile]
    split_ifs <;> rfl
  rw [hXdev] at hX ⊢
  rw [cost_eq hS hX, cost_eq hS hY]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    mul_zero, integral_zero, add_zero]
  have : 0 ≤ ∫ τ in Ioi t, exp (-(τ - t)) * ((d τ - strat (Y τ)) ^ 2 / 2) :=
    setIntegral_nonneg measurableSet_Ioi (fun τ _ => by positivity)
  linarith

/-- `profile` depends on the stock: `strat 0 = 0` and `strat 1 = 1/2`. -/
theorem dependsOnStock_profile : DependsOnStock game2 profile := by
  refine ⟨0, 0, 1, le_rfl, zero_le_one, ?_⟩
  show strat 0 ≠ strat 1
  rw [strat_of_le le_rfl (by norm_num), strat_of_ge (by norm_num)]
  norm_num

theorem solution : Stmt_solution :=
  ⟨game2, valid_game2, profile, isStationaryFNE_profile, dependsOnStock_profile⟩

end LoopGT.PollutionShapley.StockDependentFeedbackEquilibriaProof
