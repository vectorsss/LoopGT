module

public import Mathlib

/-!
# Domain `pollution_shapley`: integrals of exponentials

Real analysis that the cost formulas use: the discounted integral of a constant over `(t, ∞)`,
and the exchange of the order of integration in the discounted integral of the stock.
-/

@[expose] public section

namespace LoopGT.PollutionShapley

open MeasureTheory Set Real

/-- `τ ↦ e^{-c(τ-t)}` is integrable on `(t, ∞)` for `c > 0`. -/
theorem integrableOn_exp_decay {c : ℝ} (hc : 0 < c) (t : ℝ) :
    IntegrableOn (fun τ => exp (-(c * (τ - t)))) (Ioi t) := by
  have h : (fun τ => exp (-(c * (τ - t)))) = fun τ => exp (c * t) * exp (-c * τ) := by
    funext τ; rw [← exp_add]; ring_nf
  rw [h]
  exact (integrableOn_exp_mul_Ioi (a := -c) (by linarith) t).const_mul (exp (c * t))

/-- `∫_t^∞ e^{-c(τ-t)} dτ = 1/c` for `c > 0`. -/
theorem integral_exp_decay {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ∫ τ in Ioi t, exp (-(c * (τ - t))) = 1 / c := by
  have h : ∀ τ, exp (-(c * (τ - t))) = exp (c * t) * exp (-c * τ) := fun τ => by
    rw [← exp_add]; ring_nf
  simp_rw [h]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), neg_div_neg_eq, mul_div_assoc',
    ← exp_add]
  have : c * t + -c * t = 0 := by ring
  rw [this, exp_zero]

/-- A bounded a.e.-strongly measurable function, discounted by `e^{-c(τ-t)}` with `c > 0`, is
integrable on `(t, ∞)`. -/
theorem integrableOn_exp_decay_mul {c B : ℝ} (hc : 0 < c) (t : ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi t))) (hB : ∀ τ, |f τ| ≤ B) :
    IntegrableOn (fun τ => exp (-(c * (τ - t))) * f τ) (Ioi t) := by
  refine ((integrableOn_exp_decay hc t).mul_const B).mono'
    (((continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul hf)
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hB τ) (exp_pos _).le

/-- The exchange of the order of integration behind the cost formula: for `ρ, δ > 0` and a bounded
measurable `E`, `τ ↦ e^{-ρ(τ-t)} ∫_t^τ e^{-δ(τ-s)} E(s) ds` is integrable on `(t, ∞)` and
`∫_t^∞ e^{-ρ(τ-t)} ∫_t^τ e^{-δ(τ-s)} E(s) ds dτ = 1/(ρ+δ) ∫_t^∞ e^{-ρ(s-t)} E(s) ds`. -/
theorem integral_exp_mul_convolution {ρ δ M : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {E : ℝ → ℝ}
    (hE : Measurable E) (hM : ∀ s, |E s| ≤ M) (t : ℝ) :
    IntegrableOn (fun τ => exp (-(ρ * (τ - t))) * ∫ s in t..τ, exp (-(δ * (τ - s))) * E s)
        (Ioi t) ∧
      ∫ τ in Ioi t, exp (-(ρ * (τ - t))) * ∫ s in t..τ, exp (-(δ * (τ - s))) * E s =
        1 / (ρ + δ) * ∫ s in Ioi t, exp (-(ρ * (s - t))) * E s := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set μ := volume.restrict (Ioi t)
  let F : ℝ → ℝ → ℝ := fun τ s =>
    if s ≤ τ then exp (-(ρ * (τ - t))) * (exp (-(δ * (τ - s))) * E s) else 0
  have hFm : Measurable (Function.uncurry F) := by
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    have : Measurable fun p : ℝ × ℝ => E p.2 := hE.comp measurable_snd
    fun_prop
  have hρ2 : 0 < ρ / 2 := by linarith
  have hg : Integrable (fun p : ℝ × ℝ =>
      M * (exp (-(ρ / 2 * (p.1 - t))) * exp (-(ρ / 2 * (p.2 - t))))) (μ.prod μ) :=
    ((integrableOn_exp_decay hρ2 t).mul_prod (integrableOn_exp_decay hρ2 t)).const_mul M
  have hint : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine hg.mono' hFm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    obtain ⟨τ, s⟩ := p
    simp only [Function.uncurry_apply_pair, F]
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
      have h1 : exp (-(ρ * (τ - t))) ≤ exp (-(ρ / 2 * (τ - t))) * exp (-(ρ / 2 * (s - t))) := by
        rw [← exp_add]; apply exp_le_exp.mpr; nlinarith
      have h2 : exp (-(δ * (τ - s))) ≤ 1 := by
        apply exp_le_one_iff.mpr; nlinarith
      calc exp (-(ρ * (τ - t))) * (exp (-(δ * (τ - s))) * |E s|)
          ≤ (exp (-(ρ / 2 * (τ - t))) * exp (-(ρ / 2 * (s - t)))) * (1 * M) := by
            gcongr
            · exact hM s
        _ = _ := by ring
    · simp only [norm_zero]; positivity
  have hleft : ∀ τ ∈ Ioi t, ∫ s, F τ s ∂μ =
      exp (-(ρ * (τ - t))) * ∫ s in t..τ, exp (-(δ * (τ - s))) * E s := by
    intro τ hτ
    have : F τ = (Iic τ).indicator
        (fun s => exp (-(ρ * (τ - t))) * (exp (-(δ * (τ - s))) * E s)) := by
      funext s; simp [F, indicator, mem_Iic]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, integral_const_mul,
      intervalIntegral.integral_of_le (le_of_lt hτ)]
  have hright : ∀ s ∈ Ioi t, ∫ τ, F τ s ∂μ = 1 / (ρ + δ) * (exp (-(ρ * (s - t))) * E s) := by
    intro s hs
    have : (fun τ => F τ s) = (Ici s).indicator
        (fun τ => exp (-(ρ * (s - t))) * E s * exp (-((ρ + δ) * (τ - s)))) := by
      funext τ
      simp only [F, indicator, mem_Ici]
      split_ifs
      · have e : exp (-(ρ * (τ - t))) * exp (-(δ * (τ - s))) =
            exp (-(ρ * (s - t))) * exp (-((ρ + δ) * (τ - s))) := by
          rw [← exp_add, ← exp_add]; congr 1; ring
        linear_combination E s * e
      · rfl
    rw [this, setIntegral_indicator measurableSet_Ici,
      Set.inter_eq_right.mpr (Ici_subset_Ioi.mpr hs), integral_Ici_eq_integral_Ioi,
      integral_const_mul, integral_exp_decay (by linarith)]
    ring
  have hswap := integral_integral_swap hint
  refine ⟨?_, ?_⟩
  · have h1 : IntegrableOn (fun τ => ∫ s, F τ s ∂μ) (Ioi t) := hint.integral_prod_left
    exact h1.congr_fun hleft measurableSet_Ioi
  · calc ∫ τ in Ioi t, exp (-(ρ * (τ - t))) * ∫ s in t..τ, exp (-(δ * (τ - s))) * E s
        = ∫ τ, ∫ s, F τ s ∂μ ∂μ := (setIntegral_congr_fun measurableSet_Ioi hleft).symm
      _ = ∫ s, ∫ τ, F τ s ∂μ ∂μ := hswap
      _ = ∫ s in Ioi t, 1 / (ρ + δ) * (exp (-(ρ * (s - t))) * E s) :=
          setIntegral_congr_fun measurableSet_Ioi hright
      _ = _ := integral_const_mul _ _

end LoopGT.PollutionShapley
