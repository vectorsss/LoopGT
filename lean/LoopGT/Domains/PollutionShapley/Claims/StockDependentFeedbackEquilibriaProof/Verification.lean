module

public import LoopGT.Domains.PollutionShapley.Claims.StockDependentFeedbackEquilibriaProof.Basic

/-!
# Solution `stock_dependent_feedback_equilibria_proof`: the verification theorem

`cost_eq`: in `game2`, when one player follows an admissible open-loop path `d` and the other
plays `strat`, along a stock path `Y` from `S ≥ 0` at `t`, the cost of the first player is
`value S + ∫_t^∞ e^{-(τ-t)} (d(τ) - strat(Y(τ)))^2 / 2 dτ`.

The proof: the stock is `X(τ) = e^{-τ} Z(τ)` with `Z(τ) = e^t S + ∫_t^τ e^s E(s) ds`, absolutely
continuous, with derivative `e^τ E(τ)` at almost every `τ` (Lebesgue's differentiation theorem).
So `g(τ) = e^{-(τ-t)} value(X(τ))` is absolutely continuous, and at almost every `τ > t` its
derivative is `e^{-(τ-t)} (-value(X) + slope(X) (E - X))`, which `hjb` turns into
`e^{-(τ-t)} ((d - strat X)^2/2 - (d - 1)^2/2 - X)`. The fundamental theorem of calculus for
absolutely continuous functions integrates it over `[t, T]`, and `T → ∞` gives the formula, since
`X` stays in `[0, S + 2]` and `g(T) → 0`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.StockDependentFeedbackEquilibriaProof

open MeasureTheory Set Real Filter Topology
open LoopGT.PollutionShapley LoopGT.PollutionShapley.Game
open LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria
open LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria.Calibration

/-- A function bounded and a.e.-strongly measurable on `(t, ∞)`, discounted by `e^{-(τ-t)}`, is
integrable there. -/
theorem integrableOn_exp_mul_of_bound {t B : ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi t))) (hB : ∀ τ ∈ Ioi t, |f τ| ≤ B) :
    IntegrableOn (fun τ => exp (-(τ - t)) * f τ) (Ioi t) := by
  have h1 := integrableOn_exp_decay (c := 1) one_pos t
  simp only [one_mul] at h1
  refine (h1.mul_const B).mono' ?_ ?_
  · exact ((continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul hf
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hB τ hτ) (exp_pos _).le

/-- The stock of `game2` (`δ = 1`) as `e^{-τ} (e^t S + ∫_t^τ e^s E(s) ds)`. -/
theorem stock_eq_exp (e : game2.Emissions) (S t τ : ℝ) :
    game2.stock e S t τ = exp (-τ) * (exp t * S + ∫ s in t..τ, exp s * ∑ j, e j s) := by
  have hx : ∀ s, exp (-(game2.absorptionRate * (τ - s))) = exp (-τ) * exp s := fun s => by
    rw [← exp_add]; congr 1; show -(1 * (τ - s)) = -τ + s; ring
  unfold stock
  simp_rw [hx, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem sum_deviation (i : Fin game2.numPlayers) (d Y : ℝ → ℝ) (s : ℝ) :
    ∑ j, deviation game2 profile i d Y j s = d s + strat (Y s) := by
  fin_cases i <;> simp [deviation, profile, Fin.sum_univ_two, add_comm]

/-- The verification theorem: the cost of a player who follows `d` against `strat`. -/
theorem cost_eq {i : Fin game2.numPlayers} {S t : ℝ} (hS : 0 ≤ S) {d Y : ℝ → ℝ}
    (hY : IsStockPath game2 (deviation game2 profile i d Y) Y S t) :
    game2.playerCost i (deviation game2 profile i d Y) S t =
      value S + ∫ τ in Ioi t, exp (-(τ - t)) * ((d τ - strat (Y τ)) ^ 2 / 2) := by
  obtain ⟨hadm, hYeq⟩ := hY
  set e := deviation game2 profile i d Y with he
  have hdi : e i = d := by funext τ; simp [he, deviation]
  have hdm : Measurable d := hdi ▸ (hadm i).1
  have hdb : ∀ τ, 0 ≤ d τ ∧ d τ ≤ 1 := fun τ => by
    have := (hadm i).2 τ; rw [hdi] at this; exact this
  set E : ℝ → ℝ := fun s => ∑ j, e j s with hE
  have hEval : ∀ s, E s = d s + strat (Y s) := fun s => sum_deviation i d Y s
  have hEb : ∀ s, 0 ≤ E s ∧ E s ≤ 2 := fun s => by
    rw [hEval]
    have := hdb s; have := strat_nonneg (Y s); have := strat_le (Y s)
    constructor <;> linarith
  set F : ℝ → ℝ := fun s => exp s * E s with hF
  have hFint : ∀ a b, IntervalIntegrable F volume a b := fun a b =>
    (intervalIntegrable_sum hadm a b).continuousOn_mul continuous_exp.continuousOn
  set Z : ℝ → ℝ := fun τ => exp t * S + ∫ s in t..τ, F s with hZ
  set X : ℝ → ℝ := fun τ => exp (-τ) * Z τ with hX
  have hstock : ∀ τ, game2.stock e S t τ = X τ := fun τ => stock_eq_exp e S t τ
  have hZc : Continuous Z := continuous_const.add (intervalIntegral.continuous_primitive hFint t)
  have hXc : Continuous X := (continuous_exp.comp continuous_neg).mul hZc
  have hYX : ∀ τ, t ≤ τ → Y τ = X τ := fun τ h => (hYeq τ h).trans (hstock τ)
  have hXt : X t = S := by
    simp only [hX, hZ, intervalIntegral.integral_same, add_zero, ← mul_assoc, ← exp_add,
      neg_add_cancel, exp_zero, one_mul]
  have hXbd : ∀ τ, t ≤ τ → 0 ≤ X τ ∧ X τ ≤ S + 2 := by
    intro τ hτ
    have hI0 : 0 ≤ ∫ s in t..τ, F s :=
      intervalIntegral.integral_nonneg hτ (fun s _ => mul_nonneg (exp_pos s).le (hEb s).1)
    have hI1 : (∫ s in t..τ, F s) ≤ ∫ s in t..τ, 2 * exp s :=
      intervalIntegral.integral_mono_on hτ (hFint t τ)
        ((continuous_exp.intervalIntegrable t τ).const_mul 2) (fun s _ => by
          simp only [hF]; nlinarith [exp_pos s, (hEb s).2])
    rw [intervalIntegral.integral_const_mul, integral_exp] at hI1
    have ha := exp_pos (-τ)
    have h1 : exp (-τ) * exp τ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have h2 : exp (-τ) * exp t ≤ 1 := by
      rw [← exp_add]; exact exp_le_one_iff.mpr (by linarith)
    have h3 : 0 ≤ exp (-τ) * exp t := by positivity
    simp only [hX, hZ]
    constructor
    · positivity
    · have h4 : exp (-τ) * (∫ s in t..τ, F s) ≤ exp (-τ) * (2 * (exp τ - exp t)) :=
        mul_le_mul_of_nonneg_left hI1 ha.le
      nlinarith
  set g : ℝ → ℝ := fun τ => exp (-(τ - t)) * value (X τ) with hg
  set h1 : ℝ → ℝ := fun τ => exp (-(τ - t)) * ((d τ - 1) ^ 2 / 2 + X τ) with hh1
  set h2 : ℝ → ℝ := fun τ => exp (-(τ - t)) * ((d τ - strat (X τ)) ^ 2 / 2) with hh2
  have hkey : ∀ T, t ≤ T → g T - value S = ∫ τ in t..T, h2 τ - h1 τ := by
    intro T hT
    have hZac : AbsolutelyContinuousOnInterval Z t T :=
      (contDiffOn_const (c := exp t * S)).absolutelyContinuousOnInterval.add
        ((hFint t T).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    have hXac : AbsolutelyContinuousOnInterval X t T :=
      ((by fun_prop : ContDiff ℝ 1 (fun τ : ℝ => exp (-τ))).contDiffOn.absolutelyContinuousOnInterval).mul
        hZac
    have hmaps : MapsTo X (uIcc t T) (Ici 0) := fun τ hτ => by
      rw [uIcc_of_le hT] at hτ
      exact (hXbd τ hτ.1).1
    have hVac : AbsolutelyContinuousOnInterval (value ∘ X) t T :=
      value_lipschitzOn.comp_absolutelyContinuousOnInterval hmaps hXac
    have hgac : AbsolutelyContinuousOnInterval g t T :=
      ((by fun_prop : ContDiff ℝ 1 (fun τ : ℝ => exp (-(τ - t)))).contDiffOn.absolutelyContinuousOnInterval).mul
        hVac
    have hgt : g t = value S := by simp [hg, hXt]
    rw [← hgt, ← hgac.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(hFint t T).ae_hasDerivAt_integral] with τ hτ hmem
    rw [uIoc_of_le hT] at hmem
    have hIcc : τ ∈ uIcc t T := by rw [uIcc_of_le hT]; exact Ioc_subset_Icc_self hmem
    have hZd : HasDerivAt Z (F τ) τ := (hτ hIcc t left_mem_uIcc).const_add _
    have hXd : HasDerivAt X (-X τ + E τ) τ := by
      refine ((hasDerivAt_neg τ).exp.mul hZd).congr_deriv ?_
      have h1 : exp (-τ) * exp τ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      simp only [hX, hF]
      linear_combination E τ * h1
    have hVd := (hasDerivAt_value (X τ)).comp τ hXd
    have hed : HasDerivAt (fun τ => exp (-(τ - t))) (exp (-(τ - t)) * -1) τ :=
      ((hasDerivAt_id τ).sub_const t).neg.exp
    have hgd : HasDerivAt g (exp (-(τ - t)) * -1 * value (X τ) +
        exp (-(τ - t)) * (slope (X τ) * (-X τ + E τ))) τ := hed.mul hVd
    rw [hgd.deriv]
    have hX0 := (hXbd τ hmem.1.le).1
    have hj := hjb hX0 (d τ)
    rw [hEval, hYX τ hmem.1.le]
    simp only [hh1, hh2]
    linear_combination exp (-(τ - t)) * hj
  have hh1m : AEStronglyMeasurable (fun τ => (d τ - 1) ^ 2 / 2 + X τ) (volume.restrict (Ioi t)) :=
    (((hdm.sub_const 1).pow_const 2).div_const 2 |>.add hXc.measurable).aestronglyMeasurable
  have hh2m : AEStronglyMeasurable (fun τ => (d τ - strat (X τ)) ^ 2 / 2)
      (volume.restrict (Ioi t)) :=
    (((hdm.sub (strat_continuous.comp hXc).measurable).pow_const 2).div_const 2).aestronglyMeasurable
  have hh1i : IntegrableOn h1 (Ioi t) := integrableOn_exp_mul_of_bound (B := 1 / 2 + (S + 2)) hh1m
    (fun τ hτ => by
      have := hXbd τ (le_of_lt hτ); have := hdb τ
      rw [abs_le]; constructor <;> nlinarith)
  have hh2i : IntegrableOn h2 (Ioi t) := integrableOn_exp_mul_of_bound (B := 1 / 2) hh2m
    (fun τ hτ => by
      have := hdb τ; have := strat_nonneg (X τ); have := strat_le (X τ)
      rw [abs_le]; constructor <;> nlinarith)
  have hlim1 : Tendsto (fun T => ∫ τ in t..T, h2 τ - h1 τ) atTop
      (𝓝 (∫ τ in Ioi t, h2 τ - h1 τ)) :=
    intervalIntegral_tendsto_integral_Ioi t (hh2i.sub hh1i) tendsto_id
  have hexp0 : Tendsto (fun T => exp (-(T - t))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    exact tendsto_atTop_add_const_right _ (-t) tendsto_id |>.congr (fun T => by simp [sub_eq_add_neg])
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have hup : Tendsto (fun T => exp (-(T - t)) * (1 + (S + 2))) atTop (𝓝 0) := by
      simpa using hexp0.mul_const (1 + (S + 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop t] with T hT
      exact mul_nonneg (exp_pos _).le (value_bounds (hXbd T hT).1).1
    · filter_upwards [eventually_ge_atTop t] with T hT
      have hb := value_bounds (hXbd T hT).1
      exact mul_le_mul_of_nonneg_left (by linarith [(hXbd T hT).2]) (exp_pos _).le
  have hlim2 : Tendsto (fun T => g T - value S) atTop (𝓝 (0 - value S)) :=
    hg0.sub tendsto_const_nhds
  have heq := tendsto_nhds_unique_of_eventuallyEq hlim2 hlim1
    (by filter_upwards [eventually_ge_atTop t] with T hT; exact hkey T hT)
  rw [integral_sub hh2i hh1i] at heq
  have hcost : game2.playerCost i e S t = ∫ τ in Ioi t, h1 τ := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun τ _ => ?_)
    have hdτ : e i τ = d τ := congrFun hdi τ
    simp only [Finset.sum_singleton, emissionCost, damageCost, hdτ, hstock, hh1]
    show exp (-(1 * (τ - t))) * (1 / 2 * (d τ - 1) ^ 2 + 1 * X τ) = _
    ring_nf
  have hYint : ∫ τ in Ioi t, exp (-(τ - t)) * ((d τ - strat (Y τ)) ^ 2 / 2) =
      ∫ τ in Ioi t, h2 τ :=
    setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => by
      simp only [hh2, hYX τ (le_of_lt hτ)])
  rw [hcost, hYint]
  linarith

end LoopGT.PollutionShapley.StockDependentFeedbackEquilibriaProof
