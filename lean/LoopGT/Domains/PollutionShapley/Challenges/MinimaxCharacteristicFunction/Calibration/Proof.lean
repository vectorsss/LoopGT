module

public import LoopGT.Domains.PollutionShapley.Challenges.MinimaxCharacteristicFunction.Calibration
public import LoopGT.Domains.PollutionShapley.Lemmas.Interior

/-!
# Calibration of the challenge `minimax_characteristic_function`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`.

The proofs rest on one fact about every valid game: the cost of a coalition `K` increases with
every outsider's emission (`Game.coalitionCost_eq`, the cost formula of `Lemmas/Cost.lean`), so
the worst case for `K` is every outsider emitting `ē_j` at all times (`worstCost_eq`), and the
minimum guaranteed cost of `K` is its value when the outsiders emit `ē`
(`minimaxCharFun_eq_cost`): `flowCost K x̂ / ρ + a_k S` with `x̂ = bestEmissions K ē`. In
`gameA` at `S = t = 0` this is `2 k - k^3 / 8` for a coalition of `k` players
(`minimaxCharFun_gameA`).
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.Challenges.MinimaxCharacteristicFunction.Calibration

open MeasureTheory Set Real Finset
open LoopGT.PollutionShapley LoopGT.PollutionShapley.Game

variable {G : Game}

/-! ### The worst case for a coalition -/

/-- The members of `K` follow `e`, the others emit `ē_j` at all times. -/
def worstProfile (G : Game) (K : Finset (Fin G.numPlayers)) (e : G.Emissions) : G.Emissions :=
  fun j τ => if j ∈ K then e j τ else G.maxEmission j

theorem admissible_worstProfile (hG : G.Valid) (K : Finset (Fin G.numPlayers)) {e : G.Emissions}
    (he : G.Admissible e) : G.Admissible (worstProfile G K e) := by
  intro j
  by_cases hj : j ∈ K
  · have h : worstProfile G K e j = e j := funext fun τ => by simp [worstProfile, hj]
    rw [h]
    exact he j
  · have h : worstProfile G K e j = fun _ => G.maxEmission j :=
      funext fun τ => by simp [worstProfile, hj]
    rw [h]
    exact ⟨measurable_const, fun _ => ⟨hG.maxEmission_nonneg j, le_rfl⟩⟩

/-- The worst case for `K` is that every outsider emits `ē_j`. -/
theorem worstCost_eq (hG : G.Valid) (K : Finset (Fin G.numPlayers)) {e : G.Emissions}
    (he : G.Admissible e) (S t : ℝ) :
    worstCost G K e S t = G.coalitionCost K (worstProfile G K e) S t := by
  have hw := admissible_worstProfile hG K he
  apply IsGreatest.csSup_eq
  refine ⟨⟨worstProfile G K e, hw, fun i hi => funext fun τ => by simp [worstProfile, hi], rfl⟩,
    ?_⟩
  rintro c ⟨e', he', hK, rfl⟩
  obtain ⟨hint', heq'⟩ :=
    coalitionCost_eq hG (fun i => (he' i).1) (abs_le_of_admissible hG he') K S t
  obtain ⟨hintw, heqw⟩ :=
    coalitionCost_eq hG (fun i => (hw i).1) (abs_le_of_admissible hG hw) K S t
  rw [heq', heqw]
  gcongr ?_ + _
  refine setIntegral_mono_on hint' hintw measurableSet_Ioi
    (fun τ _ => mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  unfold flowCost
  have hmem : ∑ i ∈ K, G.emissionCost i (e' i τ) =
      ∑ i ∈ K, G.emissionCost i (worstProfile G K e i τ) :=
    sum_congr rfl (fun i hi => by simp [worstProfile, hi, hK i hi])
  rw [hmem]
  refine add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (margDamage_nonneg hG _))
  show e' j τ ≤ worstProfile G K e j τ
  by_cases hj : j ∈ K
  · simp [worstProfile, hj, hK j hj]
  · simp only [worstProfile, hj, ite_false]
    exact ((he' j).2 τ).2

/-- The minimum guaranteed cost of `K` is its value when the outsiders emit `ē`. -/
theorem minimaxCharFun_eq_cost (hG : G.Valid) (K : Finset (Fin G.numPlayers)) (S t : ℝ) :
    minimaxCharFun G K S t =
      G.flowCost K (G.bestEmissions K G.maxEmission) / G.discountRate +
        G.margDamage K.card * S := by
  have hb : ∀ j ∉ K, 0 ≤ G.maxEmission j ∧ G.maxEmission j ≤ G.maxEmission j :=
    fun j _ => ⟨hG.maxEmission_nonneg j, le_rfl⟩
  have hfix := fixesOutside_best hG K hb
  rw [← coalitionCost_const hG]
  apply IsLeast.csInf_eq
  refine ⟨⟨_, hfix.1, ?_⟩, ?_⟩
  · rw [worstCost_eq hG K hfix.1]
    congr 1
    funext j τ
    by_cases hj : j ∈ K
    · simp [worstProfile, hj]
    · simp [worstProfile, constEmissions, bestEmissions, hj]
  · rintro c ⟨e, he, rfl⟩
    rw [worstCost_eq hG K he]
    exact coalitionCost_best_le hG
      ⟨admissible_worstProfile hG K he, fun j hj τ => by simp [worstProfile, hj]⟩ S t

/-! ### The instances -/

theorem gameA_valid : gameA.Valid where
  numPlayers_pos := by norm_num
  discountRate_pos := by norm_num
  absorptionRate_pos := by norm_num
  costCoeff_pos := by norm_num
  damageCoeff_pos := by norm_num
  maxEmission_nonneg := fun _ => by norm_num
  initialStock_nonneg := le_rfl

theorem gameB_valid : gameB.Valid where
  numPlayers_pos := by norm_num
  discountRate_pos := by norm_num
  absorptionRate_pos := by norm_num
  costCoeff_pos := by norm_num
  damageCoeff_pos := by norm_num
  maxEmission_nonneg := fun i => by fin_cases i <;> simp
  initialStock_nonneg := le_rfl

theorem gameB_not_interior : ¬ gameB.InteriorEmissions := by
  intro h
  have h0 := h 0
  norm_num at h0

/-- The flow cost of `{0}` in `gameA` when player `0` emits `x` and player `1` emits `y`. -/
theorem flowCost_gameA_zero (x : Fin 2 → ℝ) :
    gameA.flowCost {0} x = (x 0 - 2) ^ 2 / 2 + (x 0 + x 1) / 2 := by
  simp [flowCost, emissionCost, margDamage, Fin.sum_univ_two]
  ring

/-- The cost of `{0}` in `gameA` under the constant profile `x`, at `S = t = 0`. -/
theorem coalitionCost_gameA_zero (x : Fin 2 → ℝ) :
    gameA.coalitionCost {0} (gameA.constEmissions x) 0 0 =
      (x 0 - 2) ^ 2 / 2 + (x 0 + x 1) / 2 := by
  rw [coalitionCost_const gameA_valid, flowCost_gameA_zero]
  norm_num

/-- In `gameA`, at `S = t = 0`, the minimum guaranteed cost of a coalition of `k` players is
`2 k - k^3 / 8`: each member emits `2 - k / 2`, each outsider `2`. -/
theorem minimaxCharFun_gameA (K : Finset (Fin 2)) :
    minimaxCharFun gameA K 0 0 = 2 * K.card - (K.card : ℝ) ^ 3 / 8 := by
  have hk : (K.card : ℝ) ≤ 2 := by
    exact_mod_cast (card_le_univ K).trans (by simp)
  have hopt : ∀ j : Fin 2, gameA.optEmission K.card j = 2 - K.card / 2 := by
    intro j
    simp only [optEmission, margDamage]
    rw [max_eq_right (by norm_num; linarith)]
    norm_num
  have hbest : gameA.bestEmissions K gameA.maxEmission =
      fun j => if j ∈ K then 2 - (K.card : ℝ) / 2 else 2 := by
    funext j
    simp only [bestEmissions]
    split_ifs
    · exact hopt j
    · rfl
  rw [minimaxCharFun_eq_cost gameA_valid, hbest]
  simp only [flowCost, emissionCost, margDamage]
  rw [sum_congr rfl (fun i hi => by rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]), sum_const, nsmul_eq_mul,
    sum_ite_mem (G := gameA)]
  norm_num
  ring

theorem minimaxCharFun_gameA_zero : minimaxCharFun gameA {0} 0 0 = 15 / 8 := by
  rw [minimaxCharFun_gameA]
  norm_num

/-- The Nash cost of player `0` at `eNA`, `F_0(0, 0) = 13/8`. -/
theorem nashCost_gameA_zero : gameA.nashCost eNA 0 0 0 = 13 / 8 := by
  unfold nashCost playerCost
  rw [coalitionCost_gameA_zero]
  norm_num

/-- The Setup's characteristic function gives `{0}` its Nash cost `13/8`. -/
theorem charFun_gameA_zero : gameA.charFun eNA {0} 0 0 = 13 / 8 := by
  unfold Game.charFun
  have h : ∃ i, ({0} : Finset (Fin gameA.numPlayers)) = {i} := ⟨0, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have hi : h.choose = 0 := (Finset.singleton_inj.mp h.choose_spec).symm
  rw [hi, nashCost_gameA_zero]

/-! ### The targets -/

theorem witness : Stmt_witness :=
  ⟨gameA_valid, gameB_valid, gameB_not_interior⟩

theorem outsidersMaximise : Stmt_outsidersMaximise := by
  unfold Stmt_outsidersMaximise
  rw [charFun_gameA_zero, minimaxCharFun_gameA_zero]
  norm_num

theorem outsidersOppose : Stmt_outsidersOppose := by
  refine ⟨gameA.constEmissions ![3 / 2, 0], admissible_const fun j => ?_, ?_⟩
  · fin_cases j <;> norm_num
  · rw [coalitionCost_gameA_zero, minimaxCharFun_gameA_zero]
    norm_num

theorem worstCaseFinite : Stmt_worstCaseFinite := by
  refine ⟨?_, minimaxCharFun_gameA_zero⟩
  have hadm : gameA.Admissible (gameA.constEmissions eNA) :=
    admissible_const fun _ => by norm_num
  have hw : worstProfile gameA {0} (gameA.constEmissions eNA) =
      gameA.constEmissions ![3 / 2, 2] := by
    funext j τ
    fin_cases j <;> simp [worstProfile, constEmissions]
  rw [worstCost_eq gameA_valid {0} hadm, hw, coalitionCost_gameA_zero]
  norm_num

theorem singletonGuaranteed : Stmt_singletonGuaranteed := by
  unfold Stmt_singletonGuaranteed
  rw [minimaxCharFun_gameA_zero, nashCost_gameA_zero]
  norm_num

/-- `k ↦ 2 k - k^3 / 8` is concave on `{0, 1, 2}`, so a coalitional function of the size alone
is convex for costs. -/
theorem convex_of_card (a b u i : ℕ) (hu : u ≤ 2) (hia : i ≤ a) (hib : i ≤ b)
    (hsum : u + i = a + b) :
    (2 * (u : ℝ) - (u : ℝ) ^ 3 / 8) + (2 * (i : ℝ) - (i : ℝ) ^ 3 / 8) ≤
      (2 * (a : ℝ) - (a : ℝ) ^ 3 / 8) + (2 * (b : ℝ) - (b : ℝ) ^ 3 / 8) := by
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  obtain rfl : u = a + b - i := by omega
  interval_cases a <;> interval_cases b <;> interval_cases i <;> norm_num

theorem costDirection : Stmt_costDirection := by
  intro K M
  simp only [minimaxCharFun_gameA]
  exact convex_of_card _ _ _ _ ((card_le_univ _).trans (by simp))
    (card_le_card inter_subset_left) (card_le_card inter_subset_right)
    (card_union_add_card_inter K M)

end LoopGT.PollutionShapley.Challenges.MinimaxCharacteristicFunction.Calibration
