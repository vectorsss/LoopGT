module

public import LoopGT.Domains.PollutionShapley.Lemmas.Value

/-!
# Domain `pollution_shapley`: the stock under constant emissions

Under constant emissions `c`, the stock from `S` at time `t` is
`S(τ) = e^{-δ(τ-t)} S + (Σ_j c_j) / δ · (1 - e^{-δ(τ-t)})` ([PZ03], (8)).
-/

@[expose] public section

namespace LoopGT.PollutionShapley

open MeasureTheory Set Real

/-- `∫_t^τ e^{-δ(τ-s)} ds = (1 - e^{-δ(τ-t)}) / δ` for `δ ≠ 0`. -/
theorem integral_exp_stock {δ : ℝ} (hδ : δ ≠ 0) (t τ : ℝ) :
    ∫ s in t..τ, exp (-(δ * (τ - s))) = (1 - exp (-(δ * (τ - t)))) / δ := by
  have hderiv : ∀ s ∈ uIcc t τ,
      HasDerivAt (fun s => exp (-(δ * (τ - s))) / δ) (exp (-(δ * (τ - s)))) s := by
    intro s _
    have h := ((((hasDerivAt_id s).const_sub τ).const_mul δ).neg.exp).div_const δ
    convert h using 1
    · rfl
    · have e1 : exp ((-fun y => δ * (τ - id y)) s) = exp (-(δ * (τ - s))) := rfl
      rw [e1]
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, mul_zero, neg_zero, exp_zero]
  ring

namespace Game

variable {G : Game}

theorem stock_const (hG : G.Valid) (c : Fin G.numPlayers → ℝ) (S t τ : ℝ) :
    G.stock (G.constEmissions c) S t τ =
      exp (-(G.absorptionRate * (τ - t))) * S +
        1 / G.absorptionRate * ((∑ j, c j) * (1 - exp (-(G.absorptionRate * (τ - t))))) := by
  unfold stock constEmissions
  rw [intervalIntegral.integral_mul_const, integral_exp_stock hG.absorptionRate_pos.ne']
  ring

end Game

end LoopGT.PollutionShapley
