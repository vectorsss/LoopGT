module

public import LoopGT.Domains.PollutionShapley.Lemmas.Cost

/-!
# Domain `pollution_shapley`: coalition values and the Nash equilibrium

From the cost formula of `Lemmas/Cost.lean`: the constant profile `bestEmissions K eN` is optimal
for the coalition `K` when the others emit `eN`, so that `F(K, S, t) = flowCost K x̂ / ρ + a_k S`;
the constant feedback Nash equilibrium is unique, `e_i^N = max 0 (ē_i - π / (γ (ρ + δ)))`; and at
it the characteristic function is `v(K, S, t) = flowCost K x̂^K / ρ + a_k S` for every `K`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley

open MeasureTheory Set Real

namespace Game

variable {G : Game}

theorem admissible_const {c : Fin G.numPlayers → ℝ}
    (hc : ∀ j, 0 ≤ c j ∧ c j ≤ G.maxEmission j) : G.Admissible (G.constEmissions c) :=
  fun j => ⟨measurable_const, fun _ => hc j⟩

theorem bestEmissions_bounds (hG : G.Valid) (K : Finset (Fin G.numPlayers))
    {eN : Fin G.numPlayers → ℝ} (heN : ∀ j ∉ K, 0 ≤ eN j ∧ eN j ≤ G.maxEmission j) (j) :
    0 ≤ G.bestEmissions K eN j ∧ G.bestEmissions K eN j ≤ G.maxEmission j := by
  unfold bestEmissions
  split_ifs with h
  · exact ⟨optEmission_nonneg _ _, optEmission_le hG _ _⟩
  · exact heN j h

theorem fixesOutside_best (hG : G.Valid) (K : Finset (Fin G.numPlayers))
    {eN : Fin G.numPlayers → ℝ} (heN : ∀ j ∉ K, 0 ≤ eN j ∧ eN j ≤ G.maxEmission j) :
    G.FixesOutside K eN (G.constEmissions (G.bestEmissions K eN)) :=
  ⟨admissible_const (bestEmissions_bounds hG K heN), fun j hj _ => by
    simp [constEmissions, bestEmissions, hj]⟩

/-- The cost of `K` at any profile that fixes the outsiders at `eN` is at least its cost at
`bestEmissions K eN`. -/
theorem coalitionCost_best_le (hG : G.Valid) {K : Finset (Fin G.numPlayers)}
    {eN : Fin G.numPlayers → ℝ} {e : G.Emissions} (he : G.FixesOutside K eN e) (S t : ℝ) :
    G.coalitionCost K (G.constEmissions (G.bestEmissions K eN)) S t ≤ G.coalitionCost K e S t := by
  obtain ⟨hint, heq⟩ :=
    coalitionCost_eq hG (fun i => (he.1 i).1) (abs_le_of_admissible hG he.1) K S t
  rw [coalitionCost_const hG, heq]
  have hρ := hG.discountRate_pos
  have hγ := hG.costCoeff_pos
  gcongr
  have hc : G.flowCost K (G.bestEmissions K eN) / G.discountRate =
      ∫ τ in Ioi t, exp (-(G.discountRate * (τ - t))) * G.flowCost K (G.bestEmissions K eN) := by
    rw [integral_mul_const, integral_exp_decay hρ]; ring
  rw [hc]
  refine setIntegral_mono_on ((integrableOn_exp_decay hρ t).mul_const _) hint measurableSet_Ioi
    (fun τ _ => mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  have := flowCost_ge hG K eN (x := fun j => e j τ) (fun i _ => ((he.1 i).2 τ).1)
    (fun j hj => he.2 j hj τ)
  have : 0 ≤ ∑ i ∈ K, G.costCoeff / 2 * (e i τ - G.optEmission K.card i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => by positivity)
  linarith

/-- `bestEmissions K eN` is optimal for `K` when the others emit `eN`. -/
theorem isCoalitionOptimal_best (hG : G.Valid) (K : Finset (Fin G.numPlayers))
    {eN : Fin G.numPlayers → ℝ} (heN : ∀ j ∉ K, 0 ≤ eN j ∧ eN j ≤ G.maxEmission j) (S t : ℝ) :
    G.IsCoalitionOptimal K eN (G.constEmissions (G.bestEmissions K eN)) S t :=
  ⟨fixesOutside_best hG K heN, fun _ he => coalitionCost_best_le hG he S t⟩

/-- `F(K, S, t) = flowCost K x̂ / ρ + a_k S`, where `x̂ = bestEmissions K eN`. -/
theorem coalitionValue_eq (hG : G.Valid) (K : Finset (Fin G.numPlayers))
    {eN : Fin G.numPlayers → ℝ} (heN : ∀ j ∉ K, 0 ≤ eN j ∧ eN j ≤ G.maxEmission j) (S t : ℝ) :
    G.coalitionValue K eN S t =
      G.flowCost K (G.bestEmissions K eN) / G.discountRate + G.margDamage K.card * S := by
  rw [← coalitionCost_const hG]
  apply IsLeast.csInf_eq
  refine ⟨⟨_, fixesOutside_best hG K heN, rfl⟩, ?_⟩
  rintro c ⟨e, he, rfl⟩
  exact coalitionCost_best_le hG he S t

/-- The constant Nash emissions: `e_i^N = max 0 (ē_i - π / (γ (ρ + δ)))`. -/
noncomputable def nashEmissions (G : Game) : Fin G.numPlayers → ℝ := fun j => G.optEmission 1 j

theorem nashEmissions_bounds (hG : G.Valid) (j : Fin G.numPlayers) :
    0 ≤ G.nashEmissions j ∧ G.nashEmissions j ≤ G.maxEmission j :=
  ⟨optEmission_nonneg _ _, optEmission_le hG _ _⟩

theorem bestEmissions_singleton_nash (i : Fin G.numPlayers) :
    G.bestEmissions {i} G.nashEmissions = G.nashEmissions := by
  funext j
  by_cases h : j = i
  · subst h; simp [bestEmissions, nashEmissions]
  · simp [bestEmissions, h]

/-- The constant feedback Nash equilibrium exists and is unique. -/
theorem isConstantFNE_iff (hG : G.Valid) (eN : Fin G.numPlayers → ℝ) :
    G.IsConstantFNE eN ↔ eN = G.nashEmissions := by
  constructor
  · rintro ⟨hadm, hfne⟩
    have hb : ∀ j, 0 ≤ eN j ∧ eN j ≤ G.maxEmission j := fun j => (hadm j).2 0
    funext i
    have h1 := hfne i 0 0 le_rfl le_rfl _
      (fixesOutside_best hG {i} (eN := eN) (fun j _ => hb j))
    unfold playerCost at h1
    rw [coalitionCost_const hG, coalitionCost_const hG] at h1
    have h2 := flowCost_ge hG {i} eN (x := eN) (fun j _ => (hb j).1) (fun _ _ => rfl)
    have hρ := hG.discountRate_pos
    have hγ := hG.costCoeff_pos
    have h3 : G.flowCost {i} eN ≤ G.flowCost {i} (G.bestEmissions {i} eN) := by
      have := (div_le_div_iff_of_pos_right hρ).mp (by linarith : G.flowCost {i} eN /
        G.discountRate ≤ G.flowCost {i} (G.bestEmissions {i} eN) / G.discountRate)
      exact this
    simp only [Finset.sum_singleton, Finset.card_singleton] at h2
    have h4 : (eN i - G.optEmission 1 i) ^ 2 ≤ 0 := by nlinarith
    have : eN i - G.optEmission 1 i = 0 := by nlinarith [sq_nonneg (eN i - G.optEmission 1 i)]
    simp only [nashEmissions]; linarith
  · rintro rfl
    refine ⟨admissible_const (nashEmissions_bounds hG), fun i S t _ _ e he => ?_⟩
    have := coalitionCost_best_le hG he S t
    rwa [bestEmissions_singleton_nash] at this

theorem exists_isConstantFNE (hG : G.Valid) : ∃ eN, G.IsConstantFNE eN :=
  ⟨_, (isConstantFNE_iff hG _).mpr rfl⟩

/-- The value of the coalition `K` at the Nash equilibrium, without the stock term:
`flowCost K x̂^K / ρ` with `x̂^K = bestEmissions K eN`. -/
noncomputable def valueConst (G : Game) (K : Finset (Fin G.numPlayers)) : ℝ :=
  G.flowCost K (G.bestEmissions K G.nashEmissions) / G.discountRate

/-- At the Nash equilibrium, `v(K, S, t) = flowCost K x̂^K / ρ + a_k S` for every coalition `K`,
singletons and `∅` included, and every `S`, `t`. -/
theorem charFun_eq (hG : G.Valid) (K : Finset (Fin G.numPlayers)) (S t : ℝ) :
    G.charFun G.nashEmissions K S t = G.valueConst K + G.margDamage K.card * S := by
  unfold charFun
  split_ifs with h
  · have hK : K = {h.choose} := h.choose_spec
    generalize h.choose = i at hK ⊢
    subst hK
    unfold nashCost playerCost
    rw [coalitionCost_const hG, valueConst, bestEmissions_singleton_nash]
  · exact coalitionValue_eq hG K (fun j _ => nashEmissions_bounds hG j) S t

end Game

end LoopGT.PollutionShapley
