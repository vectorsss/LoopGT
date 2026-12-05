module

public import LoopGT.Domains.PollutionShapley.Lemmas.Stock
public import LoopGT.Domains.PollutionShapley.Lemmas.IDP

/-!
# Domain `pollution_shapley`: the cooperative trajectory

The constant profile `x̂^I = bestEmissions I _` is optimal for the grand coalition in every
subgame, and every optimal profile agrees with it almost everywhere after the start of the
subgame, because the cost exceeds the optimum by at least
`γ/2 ∫ e^{-ρ(τ-t)} Σ_i (e_i(τ) - x̂_i)^2 dτ`. So the cooperative stock from `S^0` is the stock
under `x̂^I` whichever optimal profile is used. At the Nash equilibrium the Shapley value is
affine in the stock and does not depend on the time.
-/

@[expose] public section

namespace LoopGT.PollutionShapley

open MeasureTheory Set Real

namespace Game

variable {G : Game}

/-- The constant optimal emissions of the grand coalition, `max 0 (ē_i - n π / (γ (ρ + δ)))`. -/
noncomputable def coopEmissions (G : Game) : Fin G.numPlayers → ℝ :=
  G.bestEmissions Finset.univ 0

theorem isCooperativeOptimal_coop (hG : G.Valid) (S t : ℝ) :
    G.IsCooperativeOptimal (G.constEmissions G.coopEmissions) S t := by
  obtain ⟨hfix, hopt⟩ := isCoalitionOptimal_best hG Finset.univ (eN := 0)
    (fun j hj => absurd (Finset.mem_univ j) hj) S t
  exact ⟨hfix.1, fun e' he' => hopt e' ⟨he', fun j hj => absurd (Finset.mem_univ j) hj⟩⟩

/-- Every optimal profile of the grand coalition in `Γ(S, t)` equals `coopEmissions` almost
everywhere on `(t, ∞)`. -/
theorem ae_eq_coop_of_isCooperativeOptimal (hG : G.Valid) {e : G.Emissions} {S t : ℝ}
    (h : G.IsCooperativeOptimal e S t) :
    ∀ᵐ τ ∂(volume.restrict (Ioi t)), ∀ i, e i τ = G.coopEmissions i := by
  have hρ := hG.discountRate_pos
  have hγ := hG.costCoeff_pos
  set best := G.coopEmissions
  set N := (Finset.univ : Finset (Fin G.numPlayers)).card
  have hle := h.2 _ (isCooperativeOptimal_coop hG S t).1
  obtain ⟨hint, heq⟩ := coalitionCost_eq hG (fun i => (h.1 i).1) (abs_le_of_admissible hG h.1)
    Finset.univ S t
  rw [heq, coalitionCost_const hG] at hle
  have hc : G.flowCost Finset.univ best / G.discountRate =
      ∫ τ in Ioi t, exp (-(G.discountRate * (τ - t))) * G.flowCost Finset.univ best := by
    rw [integral_mul_const, integral_exp_decay hρ]; ring
  have hintc := (integrableOn_exp_decay hρ t).mul_const (G.flowCost Finset.univ best)
  set D : ℝ → ℝ := fun τ => exp (-(G.discountRate * (τ - t))) *
    G.flowCost Finset.univ (fun j => e j τ) -
      exp (-(G.discountRate * (τ - t))) * G.flowCost Finset.univ best with hD
  have hDint : IntegrableOn D (Ioi t) := hint.sub hintc
  have hpt : ∀ τ, G.flowCost Finset.univ best +
      ∑ i, G.costCoeff / 2 * (e i τ - G.optEmission N i) ^ 2 ≤
        G.flowCost Finset.univ (fun j => e j τ) := fun τ =>
    flowCost_ge hG Finset.univ 0 (x := fun j => e j τ) (fun i _ => ((h.1 i).2 τ).1)
      (fun j hj => absurd (Finset.mem_univ j) hj)
  have hsq : ∀ τ, 0 ≤ ∑ i, G.costCoeff / 2 * (e i τ - G.optEmission N i) ^ 2 :=
    fun τ => Finset.sum_nonneg (fun i _ => by positivity)
  have hDnn : ∀ τ, 0 ≤ D τ := fun τ => by
    simp only [hD, ← mul_sub]
    exact mul_nonneg (exp_pos _).le (by linarith [hpt τ, hsq τ])
  have hDzero : ∫ τ in Ioi t, D τ = 0 := by
    refine le_antisymm ?_ (integral_nonneg hDnn)
    rw [integral_sub hint hintc]
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun τ => hDnn τ) hDint).mp hDzero
  filter_upwards [hae] with τ hτ i
  have hflow : G.flowCost Finset.univ (fun j => e j τ) = G.flowCost Finset.univ best := by
    have := hτ; simp only [hD, Pi.zero_apply, ← mul_sub] at this
    have := (mul_eq_zero.mp this).resolve_left (exp_pos _).ne'
    linarith
  have hsum0 : ∑ i, G.costCoeff / 2 * (e i τ - G.optEmission N i) ^ 2 = 0 :=
    le_antisymm (by linarith [hpt τ]) (hsq τ)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hsum0 i
    (Finset.mem_univ i)
  have : (e i τ - G.optEmission N i) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hi with h0 | h0
    · linarith
    · exact h0
  have : e i τ = G.optEmission N i := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this; linarith
  simp only [best, coopEmissions, bestEmissions, Finset.mem_univ, ite_true]
  exact this

/-- The cooperative stock from `S^0` under any optimal profile of `Γ(S^0, 0)` is the stock under
`coopEmissions`. -/
theorem coopStock_eq (hG : G.Valid) {e : G.Emissions}
    (h : G.IsCooperativeOptimal e G.initialStock 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    G.coopStock e τ =
      stockPath G.absorptionRate G.initialStock (∑ j, G.coopEmissions j) τ := by
  have hae := (ae_restrict_iff' measurableSet_Ioi).mp (ae_eq_coop_of_isCooperativeOptimal hG h)
  have hint : ∫ s in (0 : ℝ)..τ, exp (-(G.absorptionRate * (τ - s))) * ∑ j, e j s =
      ∫ s in (0 : ℝ)..τ, exp (-(G.absorptionRate * (τ - s))) *
        ∑ j, G.constEmissions G.coopEmissions j s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with s hs hsI
    rw [uIoc_of_le hτ] at hsI
    simp only [constEmissions, hs hsI.1]
  have := stock_const hG G.coopEmissions G.initialStock 0 τ
  unfold coopStock
  rw [stock, hint, ← stock, this, stockPath, sub_zero]

theorem stockPath_nonneg {δ S0 C τ : ℝ} (hδ : 0 < δ) (hS0 : 0 ≤ S0) (hC : 0 ≤ C) (hτ : 0 ≤ τ) :
    0 ≤ stockPath δ S0 C τ := by
  unfold stockPath
  have : exp (-(δ * τ)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have := exp_pos (-(δ * τ))
  have : 0 ≤ 1 - exp (-(δ * τ)) := by linarith
  positivity

theorem coopStock_zero (e : G.Emissions) : G.coopStock e 0 = G.initialStock := by
  simp [coopStock, stock]

/-- At the Nash equilibrium the Shapley value is affine in the stock and does not depend on the
time. -/
theorem shapley_affine (hG : G.Valid) (i : Fin G.numPlayers) :
    ∃ A B : ℝ, ∀ S t, G.shapley G.nashEmissions i S t = A + B * S := by
  refine ⟨∑ K ∈ (Finset.univ : Finset (Finset (Fin G.numPlayers))).filter (fun K => i ∈ K),
      ((G.numPlayers - K.card).factorial * (K.card - 1).factorial : ℝ) /
        (G.numPlayers.factorial : ℝ) * (G.valueConst K - G.valueConst (K.erase i)),
    ∑ K ∈ (Finset.univ : Finset (Finset (Fin G.numPlayers))).filter (fun K => i ∈ K),
      ((G.numPlayers - K.card).factorial * (K.card - 1).factorial : ℝ) /
        (G.numPlayers.factorial : ℝ) *
          (G.margDamage K.card - G.margDamage (K.erase i).card), fun S t => ?_⟩
  unfold shapley
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun K _ => ?_)
  rw [charFun_eq hG, charFun_eq hG]
  ring

end Game

end LoopGT.PollutionShapley
