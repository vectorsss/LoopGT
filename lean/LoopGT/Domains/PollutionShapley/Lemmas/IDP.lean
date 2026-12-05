module

public import LoopGT.Domains.PollutionShapley.Lemmas.Integral

/-!
# Domain `pollution_shapley`: the IDP of a value affine in the stock

If a function `ψ` equals `A + B S(τ)` for `τ ≥ 0`, where
`S(τ) = e^{-δτ} S^0 + (C / δ)(1 - e^{-δτ})` is the stock under constant total emissions `C`,
then `β(t) = ρ ψ(t) - ψ'(t)` (the derivative within `[0, ∞)`) satisfies
`ψ(0) = ∫_0^t e^{-ρτ} β(τ) dτ + e^{-ρt} ψ(t)` for every `t ≥ 0` and
`ψ(0) = ∫_0^∞ e^{-ρτ} β(τ) dτ`, with the integrands integrable: [PZ03], Proposition 1, in the
form that the model of Section 5 needs.
-/

@[expose] public section

namespace LoopGT.PollutionShapley

open MeasureTheory Set Real

/-- `d/dτ e^{-cτ} = -c e^{-cτ}`. -/
theorem hasDerivAt_exp_neg_mul (c τ : ℝ) :
    HasDerivAt (fun τ => exp (-(c * τ))) (exp (-(c * τ)) * -c) τ := by
  have := ((hasDerivAt_id τ).const_mul c).neg.exp
  refine this.congr_deriv ?_
  simp

/-- The stock `S(τ) = e^{-δτ} S^0 + (1/δ)(C (1 - e^{-δτ}))` under constant total emissions
`C` from `S^0` at time `0`. -/
noncomputable def stockPath (δ S0 C τ : ℝ) : ℝ :=
  exp (-(δ * τ)) * S0 + 1 / δ * (C * (1 - exp (-(δ * τ))))

theorem hasDerivAt_stockPath {δ : ℝ} (hδ : δ ≠ 0) (S0 C τ : ℝ) :
    HasDerivAt (stockPath δ S0 C) (C - δ * stockPath δ S0 C τ) τ := by
  have h : HasDerivAt (fun τ => exp (-(δ * τ))) (exp (-(δ * τ)) * -δ) τ :=
    hasDerivAt_exp_neg_mul δ τ
  have h2 : HasDerivAt (fun τ => exp (-(δ * τ)) * S0 + 1 / δ * (C * (1 - exp (-(δ * τ)))))
      (exp (-(δ * τ)) * -δ * S0 + 1 / δ * (C * -(exp (-(δ * τ)) * -δ))) τ :=
    (h.mul_const S0).add (((h.const_sub 1).const_mul C).const_mul (1 / δ))
  refine h2.congr_deriv ?_
  unfold stockPath
  field_simp
  ring

/-- The IDP of a function affine in the stock path. -/
theorem idp_affine {ρ δ A B C S0 : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {ψ : ℝ → ℝ}
    (hψ : ∀ τ, 0 ≤ τ → ψ τ = A + B * stockPath δ S0 C τ) :
    (∀ t, 0 ≤ t → ρ * ψ t - derivWithin ψ (Ici 0) t =
        ρ * (A + B * stockPath δ S0 C t) - B * (C - δ * stockPath δ S0 C t)) ∧
      IntegrableOn (fun t => exp (-(ρ * t)) * (ρ * ψ t - derivWithin ψ (Ici 0) t)) (Ioi 0) ∧
      ψ 0 = ∫ t in Ioi 0, exp (-(ρ * t)) * (ρ * ψ t - derivWithin ψ (Ici 0) t) ∧
      ∀ t, 0 ≤ t →
        IntervalIntegrable (fun τ => exp (-(ρ * τ)) * (ρ * ψ τ - derivWithin ψ (Ici 0) τ))
            volume 0 t ∧
          ψ 0 = (∫ τ in (0 : ℝ)..t, exp (-(ρ * τ)) * (ρ * ψ τ - derivWithin ψ (Ici 0) τ)) +
            exp (-(ρ * t)) * ψ t := by
  set φ : ℝ → ℝ := fun τ => A + B * stockPath δ S0 C τ with hφ
  set βx : ℝ → ℝ := fun τ => ρ * φ τ - B * (C - δ * stockPath δ S0 C τ) with hβx
  have hφd : ∀ τ, HasDerivAt φ (B * (C - δ * stockPath δ S0 C τ)) τ := fun τ =>
    ((hasDerivAt_stockPath hδ.ne' S0 C τ).const_mul B).const_add A
  -- the IDP equals `βx` on `[0, ∞)`
  have hβ : ∀ t, 0 ≤ t → ρ * ψ t - derivWithin ψ (Ici 0) t = βx t := by
    intro t ht
    have heq : EqOn ψ φ (Ici 0) := fun τ hτ => hψ τ hτ
    rw [derivWithin_congr heq (hψ t ht),
      ((hφd t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 t ht), hψ t ht]
  -- `βx` discounted is a combination of two exponentials
  set c1 := ρ * A + B * ρ * C / δ with hc1
  set c2 := B * (ρ + δ) * (S0 - C / δ) with hc2
  have hform : ∀ τ, exp (-(ρ * τ)) * βx τ =
      c1 * exp (-(ρ * (τ - 0))) + c2 * exp (-((ρ + δ) * (τ - 0))) := by
    intro τ
    have e1 : exp (-((ρ + δ) * (τ - 0))) = exp (-(ρ * τ)) * exp (-(δ * τ)) := by
      rw [← exp_add]; ring_nf
    rw [e1, sub_zero, hc1, hc2]
    simp only [hβx, hφ, stockPath]
    field_simp
    ring
  have hint1 := integrableOn_exp_decay hρ 0
  have hint2 := integrableOn_exp_decay (add_pos hρ hδ) 0
  have hintx : IntegrableOn (fun τ => exp (-(ρ * τ)) * βx τ) (Ioi 0) := by
    simp_rw [hform]
    exact (hint1.const_mul c1).add (hint2.const_mul c2)
  have hIoi : EqOn (fun t => exp (-(ρ * t)) * (ρ * ψ t - derivWithin ψ (Ici 0) t))
      (fun τ => exp (-(ρ * τ)) * βx τ) (Ioi 0) := fun t ht => by
    simp only; rw [hβ t (le_of_lt ht)]
  have hint : IntegrableOn (fun t => exp (-(ρ * t)) * (ρ * ψ t - derivWithin ψ (Ici 0) t))
      (Ioi 0) := hintx.congr_fun hIoi.symm measurableSet_Ioi
  refine ⟨hβ, hint, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi hIoi]
    simp_rw [hform]
    rw [integral_add (hint1.const_mul c1) (hint2.const_mul c2), integral_const_mul,
      integral_const_mul, integral_exp_decay hρ, integral_exp_decay (add_pos hρ hδ),
      hψ 0 le_rfl]
    simp only [c1, c2, stockPath, mul_zero, neg_zero, exp_zero]
    field_simp
    ring
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (hint.mono_set Ioc_subset_Ioi_self)
  · have hEq : EqOn (fun τ => exp (-(ρ * τ)) * (ρ * ψ τ - derivWithin ψ (Ici 0) τ))
        (fun τ => exp (-(ρ * τ)) * βx τ) (uIcc 0 t) := fun τ hτ => by
      rw [uIcc_of_le ht] at hτ
      simp only; rw [hβ τ hτ.1]
    rw [intervalIntegral.integral_congr hEq]
    have hderiv : ∀ τ ∈ uIcc 0 t,
        HasDerivAt (fun τ => -(exp (-(ρ * τ)) * φ τ)) (exp (-(ρ * τ)) * βx τ) τ := by
      intro τ _
      have he := hasDerivAt_exp_neg_mul ρ τ
      convert (he.mul (hφd τ)).neg using 1
      simp only [hβx]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by
        simp only [hβx, hφ, stockPath]; fun_prop) _ _), hψ 0 le_rfl, hψ t ht]
    simp only [hφ, mul_zero, neg_zero, exp_zero]
    ring

end LoopGT.PollutionShapley
