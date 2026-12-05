module

public import LoopGT.Domains.PollutionShapley.Claims.MinimaxCharacteristicFunctionProof
public import LoopGT.Domains.PollutionShapley.Challenges.MinimaxCharacteristicFunction.Calibration.Proof

/-!
# Solution `minimax_characteristic_function_proof`: proof

`solution` proves `Stmt_solution`: in every valid game, the characteristic function of von
Neumann and Morgenstern is convex for costs in every subgame.

The proof. The calibration of the challenge shows that the worst case for a coalition `K` is
every outsider emitting `ē_j`, so that `v(K, S, t) = flowCost K x̂_K / ρ + a_k S`, where
`x̂_K = bestEmissions K ē` is least among the constant emissions that are nonnegative in `K` and
equal to `ē` outside `K` (`minimaxCharFun_eq_cost`, `flowCost_ge`). Given `K` and `M`, the
coalition `K ∪ M` may emit `min x̂_K x̂_M` and `K ∩ M` may emit `max x̂_K x̂_M`: both agree with
`ē` outside their coalition, since `x̂ ≤ ē`. The members' emission costs of the two pairs are
equal, player by player, and the damage terms satisfy, emission by emission,
`a_u min + a_n max ≤ a_k x̂_K + a_m x̂_M`, from `a_u + a_n = a_k + a_m` and `a_k, a_m ≤ a_u`
(`a` is linear in the size and `|K ∪ M| + |K ∩ M| = |K| + |M|`). The stock terms `a_k S` add up
to the same on both sides. No condition on `S` or `t` is needed.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.MinimaxCharacteristicFunctionProof

open Finset
open LoopGT.PollutionShapley LoopGT.PollutionShapley.Game
open LoopGT.PollutionShapley.Challenges.MinimaxCharacteristicFunction

variable {G : Game}

/-- The flow cost as one sum over the players. -/
theorem flowCost_eq_sum (K : Finset (Fin G.numPlayers)) (x : Fin G.numPlayers → ℝ) :
    G.flowCost K x =
      ∑ j, ((if j ∈ K then G.emissionCost j (x j) else 0) + G.margDamage K.card * x j) := by
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rfl

theorem margDamage_add (a b : ℕ) :
    G.margDamage (a + b) = G.margDamage a + G.margDamage b := by
  unfold margDamage
  push_cast
  ring

theorem margDamage_mono (hG : G.Valid) {a b : ℕ} (h : a ≤ b) :
    G.margDamage a ≤ G.margDamage b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [margDamage_add]
  linarith [margDamage_nonneg hG c]

/-- The minimum guaranteed cost of `K` is at most its cost at any constant emissions that are
nonnegative in `K` and equal to `ē` outside `K`. -/
theorem minimaxCharFun_le (hG : G.Valid) (K : Finset (Fin G.numPlayers))
    {x : Fin G.numPlayers → ℝ} (hx : ∀ i ∈ K, 0 ≤ x i) (hout : ∀ j ∉ K, x j = G.maxEmission j)
    (S t : ℝ) :
    minimaxCharFun G K S t ≤ G.flowCost K x / G.discountRate + G.margDamage K.card * S := by
  rw [Calibration.minimaxCharFun_eq_cost hG]
  have h := flowCost_ge hG K G.maxEmission hx hout
  have : 0 ≤ ∑ i ∈ K, G.costCoeff / 2 * (x i - G.optEmission K.card i) ^ 2 :=
    sum_nonneg fun i _ => by have := hG.costCoeff_pos; positivity
  have hρ := hG.discountRate_pos
  gcongr
  linarith

/-- The pointwise inequality behind convexity: for `a_n + a_u = a_k + a_m` with
`a_k, a_m ≤ a_u`, the damage weights satisfy `a_u min y z + a_n max y z ≤ a_k y + a_m z`. -/
theorem damage_ineq {ak am au an y z : ℝ} (hsum : au + an = ak + am) (hk : ak ≤ au)
    (hm : am ≤ au) : au * min y z + an * max y z ≤ ak * y + am * z := by
  obtain rfl : an = ak + am - au := by linarith
  rcases le_total y z with h | h
  · rw [min_eq_left h, max_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 h)]
  · rw [min_eq_right h, max_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 h)]

theorem isConvexMinimaxGame (hG : G.Valid) (S t : ℝ) : IsConvexMinimaxGame G S t := by
  intro K M
  set xK := G.bestEmissions K G.maxEmission with hxK
  set xM := G.bestEmissions M G.maxEmission with hxM
  have hbK := bestEmissions_bounds hG K (eN := G.maxEmission)
    (fun j _ => ⟨hG.maxEmission_nonneg j, le_rfl⟩)
  have hbM := bestEmissions_bounds hG M (eN := G.maxEmission)
    (fun j _ => ⟨hG.maxEmission_nonneg j, le_rfl⟩)
  have hoK : ∀ j ∉ K, xK j = G.maxEmission j := fun j hj => by simp [hxK, bestEmissions, hj]
  have hoM : ∀ j ∉ M, xM j = G.maxEmission j := fun j hj => by simp [hxM, bestEmissions, hj]
  set xU : Fin G.numPlayers → ℝ := fun j => min (xK j) (xM j) with hxU
  set xN : Fin G.numPlayers → ℝ := fun j => max (xK j) (xM j) with hxN
  have hU := minimaxCharFun_le hG (K ∪ M) (x := xU)
    (fun i _ => le_min (hbK i).1 (hbM i).1)
    (fun j hj => by
      rw [mem_union, not_or] at hj
      simp [hxU, hoK j hj.1, hoM j hj.2]) S t
  have hN := minimaxCharFun_le hG (K ∩ M) (x := xN)
    (fun i _ => le_max_of_le_left (hbK i).1)
    (fun j hj => by
      rw [mem_inter, not_and_or] at hj
      rcases hj with hj | hj
      · simp only [hxN, hoK j hj]
        exact max_eq_left (hbM j).2
      · simp only [hxN, hoM j hj]
        exact max_eq_right (hbK j).2) S t
  have hK : minimaxCharFun G K S t = G.flowCost K xK / G.discountRate + G.margDamage K.card * S :=
    Calibration.minimaxCharFun_eq_cost hG K S t
  have hM : minimaxCharFun G M S t = G.flowCost M xM / G.discountRate + G.margDamage M.card * S :=
    Calibration.minimaxCharFun_eq_cost hG M S t
  have hcard : G.margDamage (K ∪ M).card + G.margDamage (K ∩ M).card =
      G.margDamage K.card + G.margDamage M.card := by
    rw [← margDamage_add, ← margDamage_add, card_union_add_card_inter]
  have hkU : G.margDamage K.card ≤ G.margDamage (K ∪ M).card :=
    margDamage_mono hG (card_le_card subset_union_left)
  have hmU : G.margDamage M.card ≤ G.margDamage (K ∪ M).card :=
    margDamage_mono hG (card_le_card subset_union_right)
  -- The flow costs, player by player.
  have hflow : G.flowCost (K ∪ M) xU + G.flowCost (K ∩ M) xN ≤
      G.flowCost K xK + G.flowCost M xM := by
    rw [flowCost_eq_sum, flowCost_eq_sum, flowCost_eq_sum, flowCost_eq_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have hd := damage_ineq (y := xK j) (z := xM j) hcard hkU hmU
    have hem : (if j ∈ K ∪ M then G.emissionCost j (xU j) else 0) +
        (if j ∈ K ∩ M then G.emissionCost j (xN j) else 0) =
        (if j ∈ K then G.emissionCost j (xK j) else 0) +
          (if j ∈ M then G.emissionCost j (xM j) else 0) := by
      by_cases hjK : j ∈ K <;> by_cases hjM : j ∈ M
      · simp only [mem_union, mem_inter, hjK, hjM, true_or, and_self, ite_true, hxU, hxN]
        rcases le_total (xK j) (xM j) with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, add_comm]
      · simp only [mem_union, mem_inter, hjK, hjM, or_false, and_false, ite_true,
          ite_false, add_zero, hxU]
        rw [min_eq_left (by rw [hoM j hjM]; exact (hbK j).2)]
      · simp only [mem_union, mem_inter, hjK, hjM, or_true, false_and, ite_true,
          ite_false, add_zero, zero_add, hxU]
        rw [min_eq_right (by rw [hoK j hjK]; exact (hbM j).2)]
      · simp [hjK, hjM]
    simp only [hxU, hxN] at hem ⊢
    linarith
  have hρ := hG.discountRate_pos
  have hdiv : G.flowCost (K ∪ M) xU / G.discountRate + G.flowCost (K ∩ M) xN / G.discountRate ≤
      G.flowCost K xK / G.discountRate + G.flowCost M xM / G.discountRate := by
    rw [← add_div, ← add_div]
    gcongr
  have hS : G.margDamage (K ∪ M).card * S + G.margDamage (K ∩ M).card * S =
      G.margDamage K.card * S + G.margDamage M.card * S := by
    rw [← add_mul, ← add_mul, hcard]
  rw [hK, hM]
  linarith

/-- The conjecture of the challenge holds: some valid game exists, and every valid game is convex
for costs under the minimax characteristic function in every subgame. -/
theorem solution : Stmt_solution :=
  ⟨⟨Calibration.gameA, Calibration.gameA_valid, trivial⟩,
    fun _ hG _ S t _ _ => isConvexMinimaxGame hG S t⟩

end LoopGT.PollutionShapley.MinimaxCharacteristicFunctionProof
