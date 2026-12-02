module

public import LoopGT.Domains.AffineCongestion.Lemmas.Basic

/-!
# Domain `affine_congestion`: the upper bounds of [CK05]

The inequalities behind Theorems 1, 3, 5 and 7 of [CK05], for affine latencies: every pure Nash
equilibrium `A` and every pure strategy profile `P` of a valid game satisfy

* `2 Sum(A) ≤ 5 Sum(P)` (Theorem 1);
* `(2N + 1) Sum(A) ≤ (5N - 2) Sum(P)` if the game is symmetric with `N` players (Theorem 3);
* `Max(A) ≤ (1 + √(5N/2)) Max(P)` (Theorem 5);
* `Max(A) ≤ 5/2 Max(P)` if the game is symmetric (Theorem 7).
-/

@[expose] public section

namespace LoopGT.AffineCongestion

open Finset

namespace Game

variable (G : Game)

/-- Lemma 1 of [CK05] summed over the facilities:
`3 ∑_e n_e(P) f_e(n_e(A) + 1) ≤ Sum(A) + 5 Sum(P)` for all profiles `A` and `P`. -/
theorem three_mul_sum_le (hG : G.Valid) (A P : G.Profile) :
    3 * ∑ e, (G.load P e : ℝ) * G.latency e (G.load A e + 1) ≤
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

/-- [CK05], Theorem 1, cleared of denominators: `2 Sum(A) ≤ 5 Sum(P)`. -/
theorem two_mul_sumCost_le (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A)
    (hP : G.IsProfile P) : 2 * G.sumCost A ≤ 5 * G.sumCost P := by
  have h1 : G.sumCost A ≤ ∑ e, (G.load P e : ℝ) * G.latency e (G.load A e + 1) := by
    calc G.sumCost A = ∑ i, G.cost A i := rfl
      _ ≤ ∑ i, ∑ e ∈ P i, G.latency e (G.load A e + 1) :=
          Finset.sum_le_sum fun i _ =>
            (hA.2 i (P i) (hP i)).trans (G.cost_deviate_le hG A i (P i))
      _ = _ := G.sum_sum_mem_eq P _
  have h2 := G.three_mul_sum_le hG A P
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

/-- A player's cost is at most the maximum social cost. -/
theorem cost_le_maxCost (X : G.Profile) (i : Fin G.numPlayers) : G.cost X i ≤ G.maxCost X :=
  le_ciSup (Set.finite_range _).bddAbove i

/-- The maximum social cost is at most every common bound on the players' costs. -/
theorem maxCost_le (hG : G.Valid) {X : G.Profile} {c : ℝ} (h : ∀ i, G.cost X i ≤ c) :
    G.maxCost X ≤ c :=
  haveI : Nonempty (Fin G.numPlayers) := ⟨⟨0, hG.numPlayers_pos⟩⟩
  ciSup_le h

/-- The maximum social cost is nonnegative on valid games. -/
theorem maxCost_nonneg (hG : G.Valid) (X : G.Profile) : 0 ≤ G.maxCost X :=
  (G.cost_nonneg hG X ⟨0, hG.numPlayers_pos⟩).trans (G.cost_le_maxCost X _)

/-- `Sum(X) ≤ N Max(X)`. -/
theorem sumCost_le_mul_maxCost (X : G.Profile) :
    G.sumCost X ≤ G.numPlayers * G.maxCost X := by
  calc G.sumCost X = ∑ i, G.cost X i := rfl
    _ ≤ ∑ _i : Fin G.numPlayers, G.maxCost X :=
        Finset.sum_le_sum fun i _ => G.cost_le_maxCost X i
    _ = _ := by simp

/-- A facility of a player's strategy carries at least that player. -/
theorem one_le_load_of_mem (X : G.Profile) {i : Fin G.numPlayers} {e : Fin G.numFacilities}
    (h : e ∈ X i) : 1 ≤ G.load X e :=
  Finset.card_pos.2 ⟨i, by simp [h]⟩

/-- `∑_{e ∈ S} a_e n_e(A)^2 ≤ Sum(A)`. -/
theorem sum_slope_mul_load_sq_le (hG : G.Valid) (A : G.Profile)
    (S : Finset (Fin G.numFacilities)) :
    ∑ e ∈ S, G.slope e * (G.load A e : ℝ) ^ 2 ≤ G.sumCost A := by
  rw [G.sumCost_eq]
  calc ∑ e ∈ S, G.slope e * (G.load A e : ℝ) ^ 2
      ≤ ∑ e, G.slope e * (G.load A e : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun e _ _ => mul_nonneg (hG.slope_nonneg e) (sq_nonneg _)
    _ ≤ _ := Finset.sum_le_sum fun e _ => by
        have := hG.intercept_nonneg e
        have hx : (0 : ℝ) ≤ G.load A e := Nat.cast_nonneg _
        unfold latency
        nlinarith [mul_nonneg hx this]

/-- `∑_{e ∈ P_i} a_e ≤ c_i(P)`: every facility of `P_i` carries at least one player. -/
theorem sum_slope_le_cost (hG : G.Valid) (P : G.Profile) (i : Fin G.numPlayers) :
    ∑ e ∈ P i, G.slope e ≤ G.cost P i :=
  Finset.sum_le_sum fun e he => by
    have hy : (1 : ℝ) ≤ G.load P e := by exact_mod_cast G.one_le_load_of_mem P he
    have := hG.slope_nonneg e
    have := hG.intercept_nonneg e
    unfold latency
    nlinarith

/-- The first step of the proof of [CK05], Theorem 5: `c_i(A) ≤ c_i(P) + ∑_{e ∈ P_i} a_e n_e(A)`. -/
theorem cost_le_cost_add (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A)
    (hP : G.IsProfile P) (i : Fin G.numPlayers) :
    G.cost A i ≤ G.cost P i + ∑ e ∈ P i, G.slope e * G.load A e := by
  have h1 := (hA.2 i (P i) (hP i)).trans (G.cost_deviate_le hG A i (P i))
  have h2 : ∑ e ∈ P i, G.latency e (G.load A e + 1) ≤
      G.cost P i + ∑ e ∈ P i, G.slope e * G.load A e := by
    unfold cost
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hy : (1 : ℝ) ≤ G.load P e := by exact_mod_cast G.one_le_load_of_mem P he
    have := hG.slope_nonneg e
    unfold latency
    push_cast
    nlinarith
  linarith

/-- [CK05], Theorem 5, with the constant of its proof: `Max(A) ≤ (1 + √(5N/2)) Max(P)`. The
paper's Cauchy-Schwarz step is replaced by `2 s t ≤ s² + t²` with `s = √(5N/2)`. -/
theorem maxCost_le_of_isPureNash (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A)
    (hP : G.IsProfile P) :
    G.maxCost A ≤ (1 + Real.sqrt (5 * G.numPlayers / 2)) * G.maxCost P := by
  set M := G.maxCost P with hM
  set s := Real.sqrt (5 * (G.numPlayers : ℝ) / 2) with hsdef
  have hN : (1 : ℝ) ≤ G.numPlayers := by exact_mod_cast hG.numPlayers_pos
  have hs2 : s ^ 2 = 5 * G.numPlayers / 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hM0 : 0 ≤ M := G.maxCost_nonneg hG P
  have hSum : G.sumCost A ≤ s ^ 2 * M := by
    have h1 := G.two_mul_sumCost_le hG hA hP
    have h2 := G.sumCost_le_mul_maxCost P
    rw [hs2]
    nlinarith
  refine G.maxCost_le hG fun i => ?_
  have hc := G.cost_le_cost_add hG hA hP i
  have hcP : G.cost P i ≤ M := G.cost_le_maxCost P i
  have hT : 2 * s * ∑ e ∈ P i, G.slope e * G.load A e ≤
      s ^ 2 * ∑ e ∈ P i, G.slope e + ∑ e ∈ P i, G.slope e * (G.load A e : ℝ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have := hG.slope_nonneg e
    nlinarith [mul_nonneg this (sq_nonneg (s - G.load A e))]
  have h1 := G.sum_slope_le_cost hG P i
  have h2 := G.sum_slope_mul_load_sq_le hG A (P i)
  have hT' : ∑ e ∈ P i, G.slope e * G.load A e ≤ s * M := by
    have : 2 * s * ∑ e ∈ P i, G.slope e * G.load A e ≤ 2 * s * (s * M) := by
      nlinarith [mul_le_mul_of_nonneg_left (h1.trans hcP) (sq_nonneg s)]
    exact le_of_mul_le_mul_left this (by positivity)
  nlinarith

/-- [CK05], Theorem 7: in a symmetric game, `Max(A) ≤ 5/2 Max(P)`. Every player `i` may switch
to every `P_j`, so `N c_i(A) ≤ ∑_e n_e(P) f_e(n_e(A) + 1) ≤ 1/3 Sum(A) + 5/3 Sum(P)
≤ 5/2 Sum(P) ≤ 5/2 N Max(P)`. -/
theorem maxCost_le_of_isSymmetric (hG : G.Valid) (hS : G.IsSymmetric) {A P : G.Profile}
    (hA : G.IsPureNash A) (hP : G.IsProfile P) : G.maxCost A ≤ 5 / 2 * G.maxCost P := by
  have hN : (0 : ℝ) < G.numPlayers := by exact_mod_cast hG.numPlayers_pos
  have hsum := G.two_mul_sumCost_le hG hA hP
  have h3 := G.three_mul_sum_le hG A P
  have hPM := G.sumCost_le_mul_maxCost P
  refine G.maxCost_le hG fun i => ?_
  have h1 : (G.numPlayers : ℝ) * G.cost A i ≤
      ∑ e, (G.load P e : ℝ) * G.latency e (G.load A e + 1) := by
    calc (G.numPlayers : ℝ) * G.cost A i = ∑ _j : Fin G.numPlayers, G.cost A i := by simp
      _ ≤ ∑ j, ∑ e ∈ P j, G.latency e (G.load A e + 1) :=
          Finset.sum_le_sum fun j _ =>
            (hA.2 i (P j) (by rw [hS i j]; exact hP j)).trans (G.cost_deviate_le hG A i (P j))
      _ = _ := G.sum_sum_mem_eq P _
  have : (G.numPlayers : ℝ) * G.cost A i ≤ (G.numPlayers : ℝ) * (5 / 2 * G.maxCost P) := by
    nlinarith
  exact le_of_mul_le_mul_left this hN

end Game

end LoopGT.AffineCongestion
