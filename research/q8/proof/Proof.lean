module

public import LoopGT.Domains.PollutionShapley.Challenges.ConvexGameBindingEmissions
public import LoopGT.Domains.PollutionShapley.Lemmas.Value

/-! Convexity of the constrained pollution cost game, using the optimal clipped emissions. -/

@[expose] public section

namespace LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions

open Game

variable {G : Game}

private theorem damage_mono (hG : G.Valid) : Monotone G.margDamage := by
  intro a b hab
  unfold Game.margDamage
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hG.damageCoeff_pos.le)
    (add_pos hG.discountRate_pos hG.absorptionRate_pos).le

private theorem damage_modular (K M : Finset (Fin G.numPlayers)) :
    G.margDamage (K ∪ M).card + G.margDamage (K ∩ M).card =
      G.margDamage K.card + G.margDamage M.card := by
  have hc : ((K ∪ M).card : ℝ) + (K ∩ M).card = K.card + (M.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter K M
  unfold Game.margDamage
  rw [← add_div, ← add_div, ← add_mul, ← add_mul, hc]

private theorem best_le_nash (hG : G.Valid) (K : Finset (Fin G.numPlayers)) (i) :
    G.bestEmissions K G.nashEmissions i ≤ G.nashEmissions i := by
  by_cases hi : i ∈ K
  · simp only [Game.bestEmissions, hi, ite_true, Game.nashEmissions, Game.optEmission]
    apply max_le_max_left
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ hG.costCoeff_pos.le
    exact damage_mono hG (Finset.card_pos.mpr ⟨i, hi⟩)
  · simp [Game.bestEmissions, hi]

private theorem best_flow_le (hG : G.Valid) (K : Finset (Fin G.numPlayers))
    (x : Fin G.numPlayers → ℝ) (hx : ∀ i ∈ K, 0 ≤ x i)
    (hout : ∀ i ∉ K, x i = G.nashEmissions i) :
    G.flowCost K (G.bestEmissions K G.nashEmissions) ≤ G.flowCost K x := by
  have h := Game.flowCost_ge hG K G.nashEmissions hx hout
  have hγ := hG.costCoeff_pos
  have hsq : 0 ≤ ∑ i ∈ K, G.costCoeff / 2 * (x i - G.optEmission K.card i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith only [h, hsq]

private noncomputable def memberCost (G : Game) (K : Finset (Fin G.numPlayers))
    (x : Fin G.numPlayers → ℝ) (i : Fin G.numPlayers) : ℝ :=
  if i ∈ K then G.emissionCost i (x i) else 0

private theorem sum_memberCost (K : Finset (Fin G.numPlayers)) (x : Fin G.numPlayers → ℝ) :
    ∑ i ∈ K, G.emissionCost i (x i) = ∑ i, memberCost G K x i := by
  calc
    _ = ∑ i ∈ K, memberCost G K x i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [memberCost, hi]
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (by
      intro i _ hi
      simp [memberCost, hi])

private theorem damage_rearrangement (a b u d x y : ℝ) (hc : u + d = a + b)
    (ha : a ≤ u) (hb : b ≤ u) :
    u * min x y + d * max x y ≤ a * x + b * y := by
  have hd : d = a + b - u := by linarith
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h, hd]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_left h, hd]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]

/-- The best emission profiles for two coalitions give feasible candidates for the union
and intersection by taking their pointwise minimum and maximum, respectively. -/
private theorem optimal_flow_submodular (hG : G.Valid) (K M : Finset (Fin G.numPlayers)) :
    G.flowCost (K ∪ M) (G.bestEmissions (K ∪ M) G.nashEmissions) +
      G.flowCost (K ∩ M) (G.bestEmissions (K ∩ M) G.nashEmissions) ≤
      G.flowCost K (G.bestEmissions K G.nashEmissions) +
      G.flowCost M (G.bestEmissions M G.nashEmissions) := by
  let x := G.bestEmissions K G.nashEmissions
  let y := G.bestEmissions M G.nashEmissions
  let lo := fun i ↦ min (x i) (y i)
  let hi := fun i ↦ max (x i) (y i)
  have xle (i) : x i ≤ G.nashEmissions i := best_le_nash hG K i
  have yle (i) : y i ≤ G.nashEmissions i := best_le_nash hG M i
  have xout (i) (h : i ∉ K) : x i = G.nashEmissions i := by simp [x, Game.bestEmissions, h]
  have yout (i) (h : i ∉ M) : y i = G.nashEmissions i := by simp [y, Game.bestEmissions, h]
  have nonneg (A : Finset (Fin G.numPlayers)) (i) : 0 ≤ G.bestEmissions A G.nashEmissions i :=
    (Game.bestEmissions_bounds hG A (fun j _ ↦ Game.nashEmissions_bounds hG j) i).1
  have hu := best_flow_le hG (K ∪ M) lo (fun i _ ↦ le_min (nonneg K i) (nonneg M i)) (by
    intro i h
    simp only [Finset.mem_union, not_or] at h
    simp [lo, xout i h.1, yout i h.2])
  have hd := best_flow_le hG (K ∩ M) hi
    (fun i _ ↦ (nonneg K i).trans (le_max_left _ _)) (by
      intro i h
      by_cases hK : i ∈ K
      · have hM : i ∉ M := fun hM ↦ h (Finset.mem_inter.mpr ⟨hK, hM⟩)
        simp [hi, yout i hM, max_eq_right (xle i)]
      · simp [hi, xout i hK, max_eq_left (yle i)])
  have hmember (i) :
      memberCost G (K ∪ M) lo i + memberCost G (K ∩ M) hi i =
      memberCost G K x i + memberCost G M y i := by
    by_cases hK : i ∈ K <;> by_cases hM : i ∈ M
    · rcases le_total (x i) (y i) with h | h
      · simp [memberCost, hK, hM, lo, hi, min_eq_left h, max_eq_right h]
      · simp [memberCost, hK, hM, lo, hi, min_eq_right h, max_eq_left h, add_comm]
    · have h : x i ≤ y i := by rw [yout i hM]; exact xle i
      simp [memberCost, hK, hM, lo, min_eq_left h]
    · have h : y i ≤ x i := by rw [xout i hK]; exact yle i
      simp [memberCost, hK, hM, lo, min_eq_right h]
    · simp [memberCost, hK, hM]
  have hown := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hmember i)
  have hcross (i) : G.margDamage (K ∪ M).card * lo i + G.margDamage (K ∩ M).card * hi i ≤
      G.margDamage K.card * x i + G.margDamage M.card * y i :=
    damage_rearrangement _ _ _ _ _ _ (damage_modular K M)
      (damage_mono hG (Finset.card_le_card Finset.subset_union_left))
      (damage_mono hG (Finset.card_le_card Finset.subset_union_right))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hcross i)
  simp only [Finset.sum_add_distrib] at hown hsum
  apply (add_le_add hu hd).trans
  change G.flowCost (K ∪ M) lo + G.flowCost (K ∩ M) hi ≤ G.flowCost K x + G.flowCost M y
  simp only [Game.flowCost, sum_memberCost, Finset.mul_sum]
  linarith only [hown, hsum]

/-- Convexity for costs holds for every valid game, with arbitrary emission caps. -/
theorem convex_at_nash (hG : G.Valid) (S t : ℝ) : G.IsConvexGame G.nashEmissions S t := by
  intro K M
  have h := div_le_div_of_nonneg_right (optimal_flow_submodular hG K M) hG.discountRate_pos.le
  rw [add_div, add_div] at h
  have hstock := congrArg (fun a : ℝ ↦ a * S) (damage_modular (G := G) K M)
  simp only [add_mul] at hstock
  simp only [Game.charFun_eq hG, Game.valueConst]
  linarith only [h, hstock]

/-- A valid three-player game has strictly positive caps and a binding grand-coalition optimum. -/
private theorem binding_witness : LoopGT.Witness family (fun G ↦ ¬ G.InteriorEmissions) := by
  let G : Game := ⟨3, 1, 1, 1, 1, fun _ ↦ 1, 0⟩
  refine ⟨G, ?_, ?_⟩
  · change G.Valid
    constructor <;> norm_num [G]
  · intro h
    have h0 := h (0 : Fin 3)
    norm_num [G] at h0

/-- The affirmative answer to the published binding-emissions conjecture. -/
theorem solution : stmt := by
  refine ⟨binding_witness, ?_⟩
  intro G hG _binding
  refine ⟨Game.exists_isConstantFNE hG, ?_⟩
  intro eN heN S t _hS _ht
  rw [(Game.isConstantFNE_iff hG eN).mp heN]
  exact convex_at_nash hG S t

end LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions
