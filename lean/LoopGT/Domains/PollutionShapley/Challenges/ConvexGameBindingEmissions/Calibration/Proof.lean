module

public import LoopGT.Domains.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration
public import LoopGT.Domains.PollutionShapley.Lemmas.Value

/-!
# Calibration of the challenge `convex_game_binding_emissions`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`.

Every game of the calibration is valid, so its constant feedback Nash equilibrium is unique,
`Game.nashEmissions` (`Game.isConstantFNE_iff`), and its characteristic function at it is
`v(K, S, t) = valueConst K + a_k S` (`Game.charFun_eq`), with `valueConst K` a finite sum that
`norm_num` evaluates. In `symmetricGame`, `valueConst K = 3 k / 8 - 3 k (k - 1) / 32` for a
coalition of `k` players (`valueConst_symmetricGame`), so `v` depends on `K` only through `|K|`
and is convex for costs because `k ↦ v` is concave and `|K ∪ M| - |K ∩ M| ≥ ||K| - |M||`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration

open Finset
open LoopGT.PollutionShapley LoopGT.PollutionShapley.Game

/-! ### Validity and the class `IsBinding` -/

theorem symmetricGame_valid : symmetricGame.Valid where
  numPlayers_pos := by norm_num
  discountRate_pos := by norm_num
  absorptionRate_pos := by norm_num
  costCoeff_pos := by norm_num
  damageCoeff_pos := by norm_num
  maxEmission_nonneg := fun _ => by norm_num
  initialStock_nonneg := le_rfl

theorem asymmetricGame_valid : asymmetricGame.Valid where
  numPlayers_pos := by norm_num
  discountRate_pos := by norm_num
  absorptionRate_pos := by norm_num
  costCoeff_pos := by norm_num
  damageCoeff_pos := by norm_num
  maxEmission_nonneg := fun i => by fin_cases i <;> norm_num
  initialStock_nonneg := le_rfl

theorem threePlayerGame_valid : threePlayerGame.Valid where
  numPlayers_pos := by norm_num
  discountRate_pos := by norm_num
  absorptionRate_pos := by norm_num
  costCoeff_pos := by norm_num
  damageCoeff_pos := by norm_num
  maxEmission_nonneg := fun i => by fin_cases i <;> norm_num
  initialStock_nonneg := le_rfl

theorem symmetricGame_isBinding : IsBinding symmetricGame := by
  intro h
  have := h 0
  norm_num at this

theorem asymmetricGame_isBinding : IsBinding asymmetricGame := by
  intro h
  have := h 0
  norm_num at this

theorem threePlayerGame_isBinding : IsBinding threePlayerGame := by
  intro h
  have := h 0
  norm_num at this

theorem interiorGame_not_isBinding : ¬ IsBinding interiorGame := by
  intro h
  apply h
  intro i
  norm_num

/-! ### Values at the equilibrium -/

theorem nashEmissions_symmetricGame (j : Fin 2) : symmetricGame.nashEmissions j = 1 / 4 := by
  simp only [nashEmissions, optEmission, margDamage]
  norm_num

theorem nashEmissions_asymmetricGame :
    asymmetricGame.nashEmissions 0 = 0 ∧ asymmetricGame.nashEmissions 1 = 1 / 2 := by
  simp only [nashEmissions, optEmission, margDamage]
  norm_num

/-- In `symmetricGame`, the value of a coalition of `k` players without the stock term is
`3 k / 8 - 3 k (k - 1) / 32`: `0`, `3/8` and `9/16` for `k = 0, 1, 2`. -/
theorem valueConst_symmetricGame (K : Finset (Fin 2)) :
    symmetricGame.valueConst K =
      3 * (K.card : ℝ) / 8 - 3 * (K.card : ℝ) * (K.card - 1) / 32 := by
  have hK : K = ∅ ∨ K = {0} ∨ K = {1} ∨ K = {0, 1} := by
    revert K; decide
  rcases hK with rfl | rfl | rfl | rfl <;>
    simp [valueConst, flowCost, bestEmissions, emissionCost, optEmission, margDamage,
      nashEmissions, Fin.sum_univ_two] <;> norm_num

theorem charFun_symmetricGame (K : Finset (Fin 2)) (S t : ℝ) :
    symmetricGame.charFun symmetricGame.nashEmissions K S t =
      3 * (K.card : ℝ) / 8 - 3 * (K.card : ℝ) * (K.card - 1) / 32 + K.card / 2 * S := by
  rw [charFun_eq symmetricGame_valid, valueConst_symmetricGame]
  simp only [margDamage]
  norm_num

theorem charFun_asymmetricGame_zero :
    asymmetricGame.charFun asymmetricGame.nashEmissions {0} 0 0 = 9 / 32 := by
  rw [charFun_eq asymmetricGame_valid]
  simp [valueConst, flowCost, bestEmissions, emissionCost, optEmission, margDamage,
    nashEmissions, Fin.sum_univ_two]
  norm_num

/-! ### The targets -/

theorem witness : Stmt_witness :=
  ⟨symmetricGame_valid, symmetricGame_isBinding, asymmetricGame_valid, asymmetricGame_isBinding,
    threePlayerGame_valid, threePlayerGame_isBinding⟩

theorem constrainedValue : Stmt_constrainedValue := by
  intro eN heN
  rw [(isConstantFNE_iff symmetricGame_valid eN).mp heN, charFun_symmetricGame]
  norm_num

theorem clippedEquilibrium : Stmt_clippedEquilibrium := by
  intro eN heN
  rw [(isConstantFNE_iff asymmetricGame_valid eN).mp heN]
  exact ⟨nashEmissions_asymmetricGame.1, charFun_asymmetricGame_zero⟩

theorem symmetricBinding : Stmt_symmetricBinding := by
  refine ⟨symmetricGame_valid, symmetricGame_isBinding, fun eN heN => ?_⟩
  rw [(isConstantFNE_iff symmetricGame_valid eN).mp heN, charFun_symmetricGame,
    charFun_symmetricGame]
  norm_num

theorem bindingThreshold : Stmt_bindingThreshold :=
  ⟨symmetricGame_isBinding, asymmetricGame_isBinding, interiorGame_not_isBinding⟩

theorem twoPlayers : Stmt_twoPlayers :=
  ⟨rfl, asymmetricGame_valid, asymmetricGame_isBinding,
    fun h => h.2 asymmetricGame asymmetricGame_valid asymmetricGame_isBinding⟩

theorem overlappingPairs : Stmt_overlappingPairs :=
  fun _ hG eN heN S t hS ht K M => hG.2 eN heN S t hS ht K M

/-- `symmetricGame` is convex for costs at its equilibrium, in every subgame. -/
theorem isConvexAtEquilibrium_symmetricGame : IsConvexAtEquilibrium symmetricGame := by
  refine ⟨exists_isConstantFNE symmetricGame_valid, fun eN heN S t hS _ K M => ?_⟩
  rw [(isConstantFNE_iff symmetricGame_valid eN).mp heN]
  simp only [charFun_symmetricGame]
  have hsum : ((K ∪ M).card : ℝ) + (K ∩ M).card = K.card + M.card := by
    exact_mod_cast card_union_add_card_inter K M
  have hKu : (K.card : ℝ) ≤ (K ∪ M).card := by exact_mod_cast card_le_card subset_union_left
  have hMu : (M.card : ℝ) ≤ (K ∪ M).card := by exact_mod_cast card_le_card subset_union_right
  have hiK : ((K ∩ M).card : ℝ) ≤ K.card := by exact_mod_cast card_le_card inter_subset_left
  have hiM : ((K ∩ M).card : ℝ) ≤ M.card := by exact_mod_cast card_le_card inter_subset_right
  nlinarith [mul_nonneg (sub_nonneg.mpr hKu) (sub_nonneg.mpr hiM),
    mul_nonneg (sub_nonneg.mpr hMu) (sub_nonneg.mpr hiK)]

theorem costDirection : Stmt_costDirection := by
  refine ⟨isConvexAtEquilibrium_symmetricGame, fun eN heN => ?_⟩
  rw [(isConstantFNE_iff symmetricGame_valid eN).mp heN]
  simp only [charFun_symmetricGame]
  simp
  norm_num

theorem everyGame : Stmt_everyGame :=
  fun h G hG hB => h.2 G hG hB

end LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration
