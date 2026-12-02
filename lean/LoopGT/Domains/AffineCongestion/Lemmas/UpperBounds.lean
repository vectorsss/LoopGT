module

public import LoopGT.Domains.AffineCongestion.Lemmas.Basic

/-!
# Domain `affine_congestion`: the upper bounds of [CK05]

The inequalities behind Theorems 1, 3, 5 and 7 of [CK05], for affine latencies: every pure Nash
equilibrium `A` and every pure strategy profile `P` of a valid game satisfy

* `2 Sum(A) ≤ 5 Sum(P)` (Theorem 1);
* `(2N + 1) Sum(A) ≤ (5N - 2) Sum(P)` if the game is symmetric with `N` players (Theorem 3).
-/

@[expose] public section

namespace LoopGT.AffineCongestion

open Finset

namespace Game

variable (G : Game)

/-- [CK05], Theorem 1, cleared of denominators: `2 Sum(A) ≤ 5 Sum(P)`. -/
theorem two_mul_sumCost_le (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A)
    (hP : G.IsProfile P) : 2 * G.sumCost A ≤ 5 * G.sumCost P := by
  have h1 : G.sumCost A ≤ ∑ e, (G.load P e : ℝ) * G.latency e (G.load A e + 1) := by
    calc G.sumCost A = ∑ i, G.cost A i := rfl
      _ ≤ ∑ i, ∑ e ∈ P i, G.latency e (G.load A e + 1) :=
          Finset.sum_le_sum fun i _ =>
            (hA.2 i (P i) (hP i)).trans (G.cost_deviate_le hG A i (P i))
      _ = _ := G.sum_sum_mem_eq P _
  have h2 : 3 * ∑ e, (G.load P e : ℝ) * G.latency e (G.load A e + 1) ≤
      G.sumCost A + 5 * G.sumCost P := by
    rw [G.sumCost_eq A, G.sumCost_eq P, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have ha := hG.slope_nonneg e
    have hb := hG.intercept_nonneg e
    have hl := lemma1 (G.load A e) (G.load P e)
    have hx : (0 : ℝ) ≤ G.load A e := Nat.cast_nonneg _
    have hy : (0 : ℝ) ≤ G.load P e := Nat.cast_nonneg _
    unfold latency
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hl ha, mul_nonneg hb hx, mul_nonneg hb hy]
  linarith

/-- The cost summed over the players of a deviation of each of them to the same strategy `S`:
`∑_i c_i(A_{-i}, S) = ∑_{e ∈ S} (N f_e(n_e(A)) + a_e (N - n_e(A)))`. -/
theorem sum_cost_deviate (A : G.Profile) (S : Finset (Fin G.numFacilities)) :
    ∑ i, G.cost (G.deviate A i S) i =
      ∑ e ∈ S, ((G.numPlayers : ℝ) * G.latency e (G.load A e) +
        ((G.numPlayers : ℝ) * G.slope e - G.load A e * G.slope e)) := by
  simp_rw [G.cost_deviate]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  have hsplit : ∀ i, (if e ∈ A i then (0 : ℝ) else G.slope e) =
      G.slope e - if e ∈ A i then G.slope e else 0 := fun i => by split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- [CK05], Theorem 3, cleared of denominators: in a symmetric game with `N` players,
`(2N + 1) Sum(A) ≤ (5N - 2) Sum(P)`. -/
theorem sumCost_le_of_isSymmetric (hG : G.Valid) (hS : G.IsSymmetric) {A P : G.Profile}
    (hA : G.IsPureNash A) (hP : G.IsProfile P) :
    (2 * (G.numPlayers : ℝ) + 1) * G.sumCost A ≤ (5 * (G.numPlayers : ℝ) - 2) * G.sumCost P := by
  set N : ℝ := (G.numPlayers : ℝ) with hNdef
  have hN : (1 : ℝ) ≤ N := by
    rw [hNdef]
    exact_mod_cast hG.numPlayers_pos
  -- Every player deviates to every `P_j`.
  have h1 : N * G.sumCost A ≤
      ∑ e, (G.load P e : ℝ) * (N * G.latency e (G.load A e) +
        (N * G.slope e - G.load A e * G.slope e)) := by
    calc N * G.sumCost A = ∑ j : Fin G.numPlayers, ∑ i, G.cost A i := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rfl
      _ ≤ ∑ j, ∑ i, G.cost (G.deviate A i (P j)) i :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
            hA.2 i (P j) (by rw [hS i j]; exact hP j)
      _ = ∑ j, ∑ e ∈ P j, (N * G.latency e (G.load A e) +
            (N * G.slope e - G.load A e * G.slope e)) :=
          Finset.sum_congr rfl fun j _ => G.sum_cost_deviate A (P j)
      _ = _ := G.sum_sum_mem_eq P _
  have h2 : 3 * ∑ e, (G.load P e : ℝ) * (N * G.latency e (G.load A e) +
        (N * G.slope e - G.load A e * G.slope e)) ≤
      (N - 1) * G.sumCost A + (5 * N - 2) * G.sumCost P := by
    rw [G.sumCost_eq A, G.sumCost_eq P, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have ha := hG.slope_nonneg e
    have hb := hG.intercept_nonneg e
    set x : ℕ := G.load A e
    set y : ℕ := G.load P e
    have hl := lemma1 x y
    have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg _
    have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg _
    have hyy : (y : ℝ) ≤ (y : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast Nat.le_mul_self y
    have k1 : 0 ≤ G.slope e * ((N - 1) * ((x : ℝ) ^ 2 + 5 * (y : ℝ) ^ 2 - 3 * y * (x + 1))) :=
      mul_nonneg ha (mul_nonneg (by linarith) (by linarith))
    have k2 : 0 ≤ G.slope e * ((y : ℝ) ^ 2 - y) := mul_nonneg ha (by linarith)
    have k3 : 0 ≤ G.intercept e * ((N - 1) * x) := mul_nonneg hb (mul_nonneg (by linarith) hx)
    have k4 : 0 ≤ G.intercept e * ((N - 1) * y) := mul_nonneg hb (mul_nonneg (by linarith) hy)
    unfold latency
    nlinarith [k1, k2, k3, k4]
  nlinarith [h1, h2]

end Game

end LoopGT.AffineCongestion
