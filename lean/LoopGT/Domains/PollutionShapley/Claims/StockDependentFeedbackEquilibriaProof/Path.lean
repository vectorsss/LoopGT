module

public import LoopGT.Domains.PollutionShapley.Claims.StockDependentFeedbackEquilibriaProof.Basic

/-!
# Solution `stock_dependent_feedback_equilibria_proof`: the stock path of the profile

`exists_stockPath`: from every stock `S ≥ 0` at every time `t`, `profile` generates a stock path,
the solution of `Ẋ = 2 strat(X) - X`, `X(t) = S`:

* `S = 0`: `X = 0`;
* `S ≥ 1/2`: `X(τ) = 1 + (S - 1) e^{-(τ-t)}`, which stays at or above `1/2`;
* `0 < S < 1/2`: `X(τ) = S e^{τ-t}` until it reaches `1/2` at `t_1 = t + log (1/(2S))`, then
  `X(τ) = 1 - e^{-(τ-t)} / (4S)`. The two pieces meet at `t_1` with the same value and slope `1/2`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.StockDependentFeedbackEquilibriaProof

open MeasureTheory Set Real Filter Topology
open LoopGT.PollutionShapley LoopGT.PollutionShapley.Game
open LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria
open LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria.Calibration

theorem isStrategyProfile_profile : IsStrategyProfile game2 profile := fun _ =>
  ⟨strat_locallyLipschitz, fun S => ⟨strat_nonneg S, (strat_le S).trans (by norm_num)⟩⟩

theorem sum_realised (X : ℝ → ℝ) (s : ℝ) :
    ∑ j, realised game2 profile X j s = 2 * strat (X s) := by
  simp [realised, profile]

/-- A differentiable path with `Ẋ = 2 strat(X) - X` from `t` on is a stock path of `profile`. -/
theorem isStockPath_of_hasDerivAt {X X' : ℝ → ℝ} {S t : ℝ} (hXt : X t = S)
    (hd : ∀ s, HasDerivAt X (X' s) s) (hX : ∀ s, t ≤ s → X' s = 2 * strat (X s) - X s) :
    IsStockPath game2 (realised game2 profile X) X S t := by
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hadm := admissible_realised isStrategyProfile_profile hXc
  refine ⟨hadm, fun τ hτ => (stock_eq_of_hasDerivAt hτ hXt (fun s hs => ?_)
    (intervalIntegrable_sum hadm _ _)).symm⟩
  refine (hd s).congr_deriv ?_
  rw [sum_realised, hX s hs.1]
  show _ = _ - 1 * X s
  ring

theorem exists_stockPath {S : ℝ} (hS : 0 ≤ S) (t : ℝ) :
    ∃ X, IsStockPath game2 (realised game2 profile X) X S t := by
  rcases eq_or_lt_of_le hS with h0 | hpos
  · -- `S = 0`: the stock stays at `0`.
    subst h0
    refine ⟨fun _ => 0, isStockPath_of_hasDerivAt (X' := fun _ => 0) rfl
      (fun s => hasDerivAt_const s 0) (fun s _ => ?_)⟩
    rw [strat_of_le le_rfl (by norm_num)]; ring
  by_cases hhalf : 1 / 2 ≤ S
  · -- `S ≥ 1/2`: both emit `1/2` and the stock moves towards `1`.
    refine ⟨fun τ => 1 + (S - 1) * exp (-(τ - t)),
      isStockPath_of_hasDerivAt (X' := fun s => (S - 1) * (exp (-(s - t)) * -1))
        (by simp) (fun s => (((hasDerivAt_id s).sub_const t).neg.exp).const_mul (S - 1)
          |>.const_add 1) (fun s hs => ?_)⟩
    have hu := exp_pos (-(s - t))
    have hu1 : exp (-(s - t)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hge : 1 / 2 ≤ 1 + (S - 1) * exp (-(s - t)) := by
      by_cases h1 : 1 ≤ S
      · nlinarith
      · nlinarith
    rw [strat_of_ge hge]; ring
  -- `0 < S < 1/2`: the stock grows like `S e^{τ-t}` up to `1/2`, then moves towards `1`.
  push Not at hhalf
  set t1 := t + log (1 / (2 * S)) with ht1
  have hS2 : 0 < 2 * S := by linarith
  have he1 : exp (t1 - t) = 1 / (2 * S) := by
    rw [ht1, add_sub_cancel_left, exp_log (by positivity)]
  have he2 : exp (-(t1 - t)) = 2 * S := by
    rw [exp_neg, he1]; field_simp
  have hf1 : ∀ y, HasDerivAt (fun τ => S * exp (τ - t)) (S * exp (y - t)) y := fun y =>
    (((hasDerivAt_id y).sub_const t).exp.const_mul S).congr_deriv (by simp)
  have hf2 : ∀ y, HasDerivAt (fun τ => 1 - exp (-(τ - t)) / (4 * S))
      (exp (-(y - t)) / (4 * S)) y := fun y =>
    ((((hasDerivAt_id y).sub_const t).neg.exp.div_const (4 * S)).const_sub 1).congr_deriv
      (by simp; ring)
  have hval : S * exp (t1 - t) = 1 - exp (-(t1 - t)) / (4 * S) := by
    rw [he1, he2]; field_simp; ring
  have hder : S * exp (t1 - t) = exp (-(t1 - t)) / (4 * S) := by
    rw [he1, he2]; field_simp; ring
  refine ⟨fun τ => if τ ≤ t1 then S * exp (τ - t) else 1 - exp (-(τ - t)) / (4 * S),
    isStockPath_of_hasDerivAt (by
        have : t ≤ t1 := by
          rw [ht1]; have : 0 ≤ log (1 / (2 * S)) := log_nonneg (by
            rw [le_div_iff₀ hS2]; linarith)
          linarith
        simp [this])
      (hasDerivAt_ite hf1 hf2 hval hder) (fun s hs => ?_)⟩
  by_cases hs1 : s ≤ t1
  · simp only [ite_eq_left hs1]
    have hle : S * exp (s - t) ≤ 1 / 2 := by
      have : exp (s - t) ≤ exp (t1 - t) := exp_le_exp.mpr (by linarith)
      rw [he1] at this
      have := mul_le_mul_of_nonneg_left this hS
      rw [mul_one_div, div_mul_eq_div_div_swap, div_self hpos.ne'] at this
      linarith
    rw [strat_of_le (by positivity) hle]; ring
  · simp only [ite_eq_right hs1]
    have hlt : exp (-(s - t)) < 2 * S := by
      rw [← he2]; exact exp_lt_exp.mpr (by linarith)
    have hge : 1 / 2 ≤ 1 - exp (-(s - t)) / (4 * S) := by
      have : exp (-(s - t)) / (4 * S) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    rw [strat_of_ge hge]; ring

end LoopGT.PollutionShapley.StockDependentFeedbackEquilibriaProof
