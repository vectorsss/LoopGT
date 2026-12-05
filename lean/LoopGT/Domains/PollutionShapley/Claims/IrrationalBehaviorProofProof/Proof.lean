module

public import LoopGT.Domains.PollutionShapley.Claims.IrrationalBehaviorProofProof
public import LoopGT.Domains.PollutionShapley.Claims.IrrationalBehaviorProofProof.Weights
public import LoopGT.Domains.PollutionShapley.Proofs

/-!
# Solution `irrational_behavior_proof_proof`: proof

`solution` proves `Stmt_solution`, Yeung's condition in its form for costs in every valid game.

The proof. At the Nash equilibrium every coalition's value is `v(K, S, t) = c_K + a_{|K|} S`
(`Game.charFun_eq`) with `a_k = k π / (ρ + δ)`, so `a_{|K|} - a_{|K| - 1} = a_1` and the
Shapley value is `φ_i(S, t) = Σ_{K ∋ i} w_K (c_K - c_{K \ i}) + a_1 S`, the weights summing to
`1`. Each marginal cost is at most the cost of `i` alone, `c_K - c_{K \ i} ≤ c_{i}`: the
coalition `K` can let `K \ i` emit its optimum, which is below the Nash emissions, and `i` its
Nash emission; then `i`'s cost is at most `F_i`. So `F_i(S, t) - φ_i(S, t) = κ_i ≥ 0` is a
constant. The time consistency of the IDP (`timeConsistentIDP`, [PZ03], Proposition 1) gives
`φ_i(S^0, 0) = ∫_0^t e^{-ρτ} β_i + e^{-ρt} φ_i(S^I(t), t)`, so the right side of the condition
is `φ_i(S^0, 0) + e^{-ρt} κ_i ≤ φ_i(S^0, 0) + κ_i = F_i(S^0, 0)`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley.IrrationalBehaviorProofProof

open Finset Real MeasureTheory LoopGT.PollutionShapley.Game
open LoopGT.PollutionShapley.Challenges.IrrationalBehaviorProof

variable {G : Game}

/-- `a_{m+1} - a_m = a_1`. -/
theorem margDamage_succ_sub (G : Game) (m : ℕ) :
    G.margDamage (m + 1) - G.margDamage m = G.margDamage 1 := by
  unfold Game.margDamage; push_cast; ring

/-- A coalition of at least one player emits no more than the Nash emissions. -/
theorem optEmission_le_nash (hG : G.Valid) {k : ℕ} (hk : 1 ≤ k) (j : Fin G.numPlayers) :
    G.optEmission k j ≤ G.nashEmissions j := by
  unfold Game.nashEmissions Game.optEmission
  apply max_le_max le_rfl
  have hπ := hG.damageCoeff_pos
  have hρδ : 0 < G.discountRate + G.absorptionRate :=
    add_pos hG.discountRate_pos hG.absorptionRate_pos
  have hk' : ((1 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr hk
  have h1 : G.margDamage 1 ≤ G.margDamage k := by
    unfold Game.margDamage
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk' hπ.le) hρδ.le
  have := div_le_div_of_nonneg_right h1 hG.costCoeff_pos.le
  linarith

/-- The marginal cost of `i` to a coalition is at most its cost alone at the Nash equilibrium:
`c_K - c_{K \ i} ≤ c_{i}`. -/
theorem valueConst_sub_erase_le (hG : G.Valid) {K : Finset (Fin G.numPlayers)}
    {i : Fin G.numPlayers} (hi : i ∈ K) :
    G.valueConst K - G.valueConst (K.erase i) ≤ G.valueConst {i} := by
  set y := G.bestEmissions (K.erase i) G.nashEmissions with hy
  have hy0 : ∀ j, 0 ≤ y j := fun j =>
    (bestEmissions_bounds hG _ (fun j _ => nashEmissions_bounds hG j) j).1
  have hyout : ∀ j ∉ K, y j = G.nashEmissions j := by
    intro j hj
    have : j ∉ K.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    simp [y, Game.bestEmissions, this]
  have hge := flowCost_ge hG K G.nashEmissions (x := y) (fun j _ => hy0 j) hyout
  have hsq : 0 ≤ ∑ l ∈ K, G.costCoeff / 2 * (y l - G.optEmission K.card l) ^ 2 :=
    sum_nonneg (fun _ _ => by have := hG.costCoeff_pos; positivity)
  have hyi : y i = G.nashEmissions i := by simp [y, Game.bestEmissions]
  have hsum : ∑ j, y j ≤ ∑ j, G.nashEmissions j := by
    apply sum_le_sum
    intro j _
    by_cases hj : j ∈ K.erase i
    · simp only [y, Game.bestEmissions, hj, ↓reduceIte]
      exact optEmission_le_nash hG (Finset.card_pos.mpr ⟨j, hj⟩) j
    · simp [y, Game.bestEmissions, hj]
  have hcard : K.card = (K.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
  have hsplit : G.flowCost K y = G.flowCost (K.erase i) y + G.emissionCost i (y i) +
      G.margDamage 1 * ∑ j, y j := by
    unfold Game.flowCost
    rw [← Finset.add_sum_erase K _ hi, hcard, ← margDamage_succ_sub G (K.erase i).card]
    ring
  have hsingle : G.valueConst {i} = (G.emissionCost i (G.nashEmissions i) +
      G.margDamage 1 * ∑ j, G.nashEmissions j) / G.discountRate := by
    unfold Game.valueConst Game.flowCost
    rw [bestEmissions_singleton_nash]
    simp
  have hK : G.valueConst K = G.flowCost K (G.bestEmissions K G.nashEmissions) / G.discountRate :=
    rfl
  have hKe : G.valueConst (K.erase i) = G.flowCost (K.erase i) y / G.discountRate := rfl
  have hm1 := margDamage_nonneg hG 1
  have hρ := hG.discountRate_pos
  rw [hsingle, hK, hKe, div_sub_div_same, div_le_div_iff_of_pos_right hρ]
  have := mul_le_mul_of_nonneg_left hsum hm1
  rw [hyi] at hsplit
  linarith

/-- At the Nash equilibrium, `F_i(S, t) = c_{i} + a_1 S`. -/
theorem nashCost_eq (hG : G.Valid) (i : Fin G.numPlayers) (S t : ℝ) :
    G.nashCost G.nashEmissions i S t = G.valueConst {i} + G.margDamage 1 * S := by
  unfold Game.nashCost Game.playerCost
  rw [coalitionCost_const hG, Game.valueConst, bestEmissions_singleton_nash,
    Finset.card_singleton]

/-- At the Nash equilibrium the Shapley value is `Σ_{K ∋ i} w_K (c_K - c_{K \ i} + a_1 S)`. -/
theorem shapley_eq (hG : G.Valid) (i : Fin G.numPlayers) (S t : ℝ) :
    G.shapley G.nashEmissions i S t =
      ∑ K ∈ (univ : Finset (Finset (Fin G.numPlayers))).filter (fun K => i ∈ K),
        weight G.numPlayers K *
          (G.valueConst K - G.valueConst (K.erase i) + G.margDamage 1 * S) := by
  unfold Game.shapley
  refine sum_congr rfl fun K hK => ?_
  have hi := (mem_filter.mp hK).2
  rw [charFun_eq hG, charFun_eq hG, weight]
  have hc : K.card = (K.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
  have hm : G.margDamage K.card = G.margDamage (K.erase i).card + G.margDamage 1 := by
    rw [hc]; linarith [margDamage_succ_sub G (K.erase i).card]
  rw [hm]
  ring

/-- `F_i - φ_i` is a nonnegative constant: the Shapley value is individually rational. -/
theorem nashCost_sub_shapley (hG : G.Valid) (i : Fin G.numPlayers) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ S t,
      G.nashCost G.nashEmissions i S t = G.shapley G.nashEmissions i S t + κ := by
  set s := (univ : Finset (Finset (Fin G.numPlayers))).filter (fun K => i ∈ K)
  refine ⟨∑ K ∈ s, weight G.numPlayers K *
      (G.valueConst {i} - (G.valueConst K - G.valueConst (K.erase i))), ?_, fun S t => ?_⟩
  · refine sum_nonneg fun K hK => mul_nonneg (weight_nonneg _ _) ?_
    linarith [valueConst_sub_erase_le hG (mem_filter.mp hK).2]
  · rw [nashCost_eq hG, shapley_eq hG, ← sum_add_distrib]
    have hw : ∑ K ∈ s, weight G.numPlayers K = 1 := sum_weight i
    have : ∑ K ∈ s, (weight G.numPlayers K *
          (G.valueConst K - G.valueConst (K.erase i) + G.margDamage 1 * S) +
        weight G.numPlayers K *
          (G.valueConst {i} - (G.valueConst K - G.valueConst (K.erase i)))) =
        ∑ K ∈ s, weight G.numPlayers K * (G.valueConst {i} + G.margDamage 1 * S) :=
      sum_congr rfl fun K _ => by ring
    rw [this, ← sum_mul, hw, one_mul]

theorem solution : Stmt_solution := by
  obtain ⟨-, htc⟩ := LoopGT.PollutionShapley.timeConsistentIDP
  refine ⟨⟨exampleGame, exampleGame_valid, trivial⟩, fun G hG _ => ?_⟩
  obtain ⟨hex1, hex2, hall⟩ := htc G hG trivial
  refine ⟨hex1, hex2, fun eN heN eI heI i t ht => ?_⟩
  obtain ⟨-, htcs⟩ := hall eN heN eI heI
  obtain ⟨hint, heq⟩ := htcs i t ht
  refine ⟨hint, ?_⟩
  rw [isConstantFNE_iff hG] at heN
  subst heN
  obtain ⟨κ, hκ, hF⟩ := nashCost_sub_shapley hG i
  have hexp : exp (-(G.discountRate * t)) ≤ 1 :=
    exp_le_one_iff.mpr (by nlinarith [hG.discountRate_pos])
  unfold deviationCost
  rw [hF, hF, mul_add]
  nlinarith [mul_le_mul_of_nonneg_right hexp hκ]

end LoopGT.PollutionShapley.IrrationalBehaviorProofProof
