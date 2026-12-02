module

public import LoopGT.Domains.AffineCongestion.Claims.SymmetricMaxCostExact
public import LoopGT.Domains.AffineCongestion.Lemmas.UpperBounds

/-!
# Claim `symmetric_max_cost_exact`: the upper bounds

In a valid symmetric game with `N` players, every pure Nash equilibrium `A`, every profile `P`
and every player `i` satisfy

* `2 (N + 1) c_i(A) ≤ (5N + 1) Max(P)`, so `Max(A) ≤ (5N + 1)/(2N + 2) Max(P)`;
* `3 c_i(A) ≤ 5 Max(P)` if `N = 2`;
* `c_i(A) ≤ Max(P)` if `N = 1`.

Write `x_e = n_e(A)`, `y_e = n_e(P)` and `z_e = [e ∈ A_i]`. Player `i` may switch to every
`P_j`, so `N c_i(A) ≤ ∑_e y_e (f_e(x_e) + (1 - z_e) a_e)`; every player may switch to every
`P_j`, so `N Sum(A) ≤ ∑_e y_e (N f_e(x_e) + N a_e - x_e a_e)`. A combination of the two with
nonnegative multipliers bounds `D c_i(A)` by a multiple of `Sum(P) ≤ N Max(P)`, facility by
facility (`mul_cost_le_of_facility`). The inequality of each facility needs that the loads are
natural numbers.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.SymmetricMaxCostExact

open Finset

/-- Player `i` switches to every `P_j`:
`N c_i(A) ≤ ∑_e n_e(P) (f_e(n_e(A)) + (1 - [e ∈ A_i]) a_e)`. -/
theorem mul_cost_le (G : Game) (hS : G.IsSymmetric) {A P : G.Profile} (hA : G.IsPureNash A)
    (hP : G.IsProfile P) (i : Fin G.numPlayers) :
    (G.numPlayers : ℝ) * G.cost A i ≤
      ∑ e, (G.load P e : ℝ) * (G.latency e (G.load A e) +
        (1 - if e ∈ A i then (1 : ℝ) else 0) * G.slope e) := by
  calc (G.numPlayers : ℝ) * G.cost A i = ∑ _j : Fin G.numPlayers, G.cost A i := by simp
    _ ≤ ∑ j, G.cost (G.deviate A i (P j)) i :=
        Finset.sum_le_sum fun j _ => hA.2 i (P j) (by rw [hS i j]; exact hP j)
    _ = ∑ j, ∑ e ∈ P j, (G.latency e (G.load A e) +
          (1 - if e ∈ A i then (1 : ℝ) else 0) * G.slope e) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [G.cost_deviate]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
    _ = _ := G.sum_sum_mem_eq P _

/-- Every player switches to every `P_j`:
`N Sum(A) ≤ ∑_e n_e(P) (N f_e(n_e(A)) + N a_e - n_e(A) a_e)`. -/
theorem mul_sumCost_le (G : Game) (hS : G.IsSymmetric) {A P : G.Profile} (hA : G.IsPureNash A)
    (hP : G.IsProfile P) :
    (G.numPlayers : ℝ) * G.sumCost A ≤
      ∑ e, (G.load P e : ℝ) * ((G.numPlayers : ℝ) * G.latency e (G.load A e) +
        ((G.numPlayers : ℝ) * G.slope e - G.load A e * G.slope e)) := by
  calc (G.numPlayers : ℝ) * G.sumCost A = ∑ _j : Fin G.numPlayers, ∑ i, G.cost A i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
    _ ≤ ∑ j, ∑ i, G.cost (G.deviate A i (P j)) i :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
          hA.2 i (P j) (by rw [hS i j]; exact hP j)
    _ = ∑ j, ∑ e ∈ P j, ((G.numPlayers : ℝ) * G.latency e (G.load A e) +
          ((G.numPlayers : ℝ) * G.slope e - G.load A e * G.slope e)) :=
        Finset.sum_congr rfl fun j _ => G.sum_cost_deviate A (P j)
    _ = _ := G.sum_sum_mem_eq P _

/-- A player's cost as a sum over all facilities: `c_i(A) = ∑_e [e ∈ A_i] f_e(n_e(A))`. -/
theorem cost_eq_sum (G : Game) (A : G.Profile) (i : Fin G.numPlayers) :
    G.cost A i = ∑ e, (if e ∈ A i then (1 : ℝ) else 0) * G.latency e (G.load A e) := by
  unfold Game.cost
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp

/-- The combination: if, facility by facility, `D z f(x)` is at most `m₁` times the slack of the
deviations of player `i`, plus the slack of the deviations of all players, plus
`m₃ y f(y)`, then `D c_i(A) ≤ m₃ Sum(P)`. -/
theorem mul_cost_le_of_facility (G : Game) (hG : G.Valid) (hS : G.IsSymmetric)
    {A P : G.Profile} (hA : G.IsPureNash A) (hP : G.IsProfile P) (i : Fin G.numPlayers)
    (D m₁ m₃ : ℝ) (hm₁ : 0 ≤ m₁)
    (hfac : ∀ (x y : ℕ) (z a b : ℝ), (z = 0 ∨ (z = 1 ∧ 1 ≤ x)) → 0 ≤ a → 0 ≤ b →
      D * (z * (a * x + b)) ≤
        m₁ * ((G.numPlayers : ℝ) * (z * (a * x + b)) - y * (a * x + b + (1 - z) * a)) +
          ((G.numPlayers : ℝ) * (x * (a * x + b)) -
            y * ((G.numPlayers : ℝ) * (a * x + b) + ((G.numPlayers : ℝ) * a - x * a))) +
          m₃ * (y * (a * y + b))) :
    D * G.cost A i ≤ m₃ * G.sumCost P := by
  set N : ℝ := (G.numPlayers : ℝ) with hN
  have h1 := mul_cost_le G hS hA hP i
  have h2 := mul_sumCost_le G hS hA hP
  rw [← hN] at h1 h2
  have hc := cost_eq_sum G A i
  rw [G.sumCost_eq A] at h2
  rw [G.sumCost_eq P]
  set z : Fin G.numFacilities → ℝ := fun e => if e ∈ A i then (1 : ℝ) else 0 with hz
  have h3 : ∑ e, D * (z e * G.latency e (G.load A e)) ≤
      ∑ e, (m₁ * (N * (z e * G.latency e (G.load A e)) - (G.load P e : ℝ) *
          (G.latency e (G.load A e) + (1 - z e) * G.slope e)) +
        (N * ((G.load A e : ℝ) * G.latency e (G.load A e)) - (G.load P e : ℝ) *
          (N * G.latency e (G.load A e) + (N * G.slope e - G.load A e * G.slope e))) +
        m₃ * ((G.load P e : ℝ) * G.latency e (G.load P e))) := by
    refine Finset.sum_le_sum fun e _ => ?_
    have hze : z e = 0 ∨ (z e = 1 ∧ 1 ≤ G.load A e) := by
      by_cases he : e ∈ A i
      · exact Or.inr ⟨by simp [hz, he], G.one_le_load_of_mem A he⟩
      · exact Or.inl (by simp [hz, he])
    have := hfac (G.load A e) (G.load P e) (z e) (G.slope e) (G.intercept e) hze
      (hG.slope_nonneg e) (hG.intercept_nonneg e)
    unfold Game.latency
    exact this
  rw [← Finset.mul_sum] at h3
  have hsum : ∑ e, (m₁ * (N * (z e * G.latency e (G.load A e)) - (G.load P e : ℝ) *
          (G.latency e (G.load A e) + (1 - z e) * G.slope e)) +
        (N * ((G.load A e : ℝ) * G.latency e (G.load A e)) - (G.load P e : ℝ) *
          (N * G.latency e (G.load A e) + (N * G.slope e - G.load A e * G.slope e))) +
        m₃ * ((G.load P e : ℝ) * G.latency e (G.load P e))) =
      m₁ * (N * ∑ e, z e * G.latency e (G.load A e) - ∑ e, (G.load P e : ℝ) *
          (G.latency e (G.load A e) + (1 - z e) * G.slope e)) +
        (N * ∑ e, (G.load A e : ℝ) * G.latency e (G.load A e) - ∑ e, (G.load P e : ℝ) *
          (N * G.latency e (G.load A e) + (N * G.slope e - G.load A e * G.slope e))) +
        m₃ * ∑ e, (G.load P e : ℝ) * G.latency e (G.load P e) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hsum, ← hc] at h3
  have h1' : N * G.cost A i ≤ ∑ e, (G.load P e : ℝ) *
      (G.latency e (G.load A e) + (1 - z e) * G.slope e) := h1
  nlinarith [mul_le_mul_of_nonneg_left h1' hm₁]

/-- The slopes of a facility that player `i` does not use, for `N` players:
`3N x y + (3N + 1) y ≤ N x² + (5N + 1) y²` for natural numbers `x`, `y`. -/
theorem slope_le_of_not_mem (N : ℝ) (hN : 1 ≤ N) (x y : ℕ) :
    3 * N * x * y + (3 * N + 1) * y - N * (x : ℝ) ^ 2 - (5 * N + 1) * (y : ℝ) ^ 2 ≤ 0 := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  rcases y with _ | _ | y
  · push_cast
    nlinarith [sq_nonneg (x : ℝ)]
  · push_cast
    have hx : (0 : ℝ) ≤ ((x : ℝ) - 1) * ((x : ℝ) - 2) := by
      rcases x with _ | _ | x
      · norm_num
      · norm_num
      · push_cast
        nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N) hx]
  · push_cast
    have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N) (sq_nonneg (2 * (x : ℝ) - 3 * (y + 2))),
      mul_nonneg (by linarith : (0 : ℝ) ≤ N) hy]

/-- The slopes of a facility that player `i` uses, for `N` players:
`N x + 3N x y + N y ≤ N x² + (5N + 1) y²` for natural numbers `x ≥ 1`, `y`. -/
theorem slope_le_of_mem (N : ℝ) (hN : 1 ≤ N) (x y : ℕ) (hx : 1 ≤ x) :
    N * x + 3 * N * x * y - N * (x : ℝ) ^ 2 + N * y - (5 * N + 1) * (y : ℝ) ^ 2 ≤ 0 := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  rcases y with _ | _ | y
  · push_cast
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N) (by linarith : (0 : ℝ) ≤ x - 1)]
  · push_cast
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N) (sq_nonneg ((x : ℝ) - 2))]
  · push_cast
    have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N)
        (sq_nonneg (2 * (x : ℝ) - 3 * (y + 2) - 1)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ N) hy, mul_nonneg hy hy]

/-- The slopes of a facility that player `i` does not use, for two players:
`3 x y + 4 y ≤ 2 x² + 5 y²` for natural numbers `x`, `y`. -/
theorem slope_le_of_not_mem_two (x y : ℕ) :
    3 * (x : ℝ) * y + 4 * y - 2 * (x : ℝ) ^ 2 - 5 * (y : ℝ) ^ 2 ≤ 0 := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  rcases y with _ | _ | y
  · push_cast
    nlinarith [sq_nonneg (x : ℝ)]
  · push_cast
    have hx : (0 : ℝ) ≤ (2 * (x : ℝ) - 1) * ((x : ℝ) - 1) := by
      rcases x with _ | x
      · norm_num
      · push_cast
        nlinarith
    nlinarith
  · push_cast
    have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    nlinarith [sq_nonneg (4 * (x : ℝ) - 3 * (y + 2))]

/-- The slopes of a facility that player `i` uses, for two players:
`2 x + 3 x y + 2 y ≤ 2 x² + 5 y²` for natural numbers `x ≥ 1`, `y`. -/
theorem slope_le_of_mem_two (x y : ℕ) (hx : 1 ≤ x) :
    2 * (x : ℝ) + 3 * (x : ℝ) * y - 2 * (x : ℝ) ^ 2 + 2 * y - 5 * (y : ℝ) ^ 2 ≤ 0 := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  rcases y with _ | _ | y
  · push_cast
    nlinarith
  · push_cast
    have h : (0 : ℝ) ≤ (2 * (x : ℝ) - 3) * ((x : ℝ) - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
      rcases k with _ | k
      · norm_num
      · push_cast
        nlinarith
    nlinarith
  · push_cast
    have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    nlinarith [sq_nonneg (4 * (x : ℝ) - 3 * (y + 2) - 2)]

/-- In a valid symmetric game with `N` players, `2 (N + 1) c_i(A) ≤ (5N + 1) Max(P)`. -/
theorem two_mul_cost_le (G : Game) (hG : G.Valid) (hS : G.IsSymmetric) {A P : G.Profile}
    (hA : G.IsPureNash A) (hP : G.IsProfile P) (i : Fin G.numPlayers) :
    2 * ((G.numPlayers : ℝ) + 1) * G.cost A i ≤
      (5 * (G.numPlayers : ℝ) + 1) * G.maxCost P := by
  have hN : (1 : ℝ) ≤ G.numPlayers := by exact_mod_cast hG.numPlayers_pos
  have h := mul_cost_le_of_facility G hG hS hA hP i (2 * (G.numPlayers : ℝ) *
    ((G.numPlayers : ℝ) + 1)) (2 * (G.numPlayers : ℝ) + 1) (5 * (G.numPlayers : ℝ) + 1)
    (by linarith) (by
      intro x y z a b hz ha hb
      have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
      rcases hz with rfl | ⟨rfl, hx⟩
      · have k := slope_le_of_not_mem _ hN x y
        nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ -(3 * (G.numPlayers : ℝ) * x * y +
            (3 * G.numPlayers + 1) * y - G.numPlayers * (x : ℝ) ^ 2 -
            (5 * G.numPlayers + 1) * (y : ℝ) ^ 2)),
          mul_nonneg hb (by positivity : (0 : ℝ) ≤ G.numPlayers * x + 2 * G.numPlayers * y)]
      · have k := slope_le_of_mem _ hN x y hx
        have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
        nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ -(G.numPlayers * (x : ℝ) +
            3 * G.numPlayers * x * y - G.numPlayers * (x : ℝ) ^ 2 + G.numPlayers * y -
            (5 * G.numPlayers + 1) * (y : ℝ) ^ 2)),
          mul_nonneg hb (mul_nonneg (by linarith : (0 : ℝ) ≤ G.numPlayers)
            (by linarith : (0 : ℝ) ≤ x - 1 + 2 * y))])
  have hPM := G.sumCost_le_mul_maxCost P
  have hM := G.maxCost_nonneg hG P
  have : (G.numPlayers : ℝ) * (2 * ((G.numPlayers : ℝ) + 1) * G.cost A i) ≤
      (G.numPlayers : ℝ) * ((5 * (G.numPlayers : ℝ) + 1) * G.maxCost P) := by
    nlinarith [mul_le_mul_of_nonneg_left hPM (by linarith : (0 : ℝ) ≤ 5 * G.numPlayers + 1)]
  exact le_of_mul_le_mul_left this (by linarith)

/-- In a valid symmetric game with two players, `3 c_i(A) ≤ 5 Max(P)`. -/
theorem three_mul_cost_le (G : Game) (hG : G.Valid) (hS : G.IsSymmetric) (h2 : G.numPlayers = 2)
    {A P : G.Profile} (hA : G.IsPureNash A) (hP : G.IsProfile P) (i : Fin G.numPlayers) :
    3 * G.cost A i ≤ 5 * G.maxCost P := by
  have hN : (G.numPlayers : ℝ) = 2 := by exact_mod_cast h2
  have h := mul_cost_le_of_facility G hG hS hA hP i 6 2 5 (by norm_num) (by
      intro x y z a b hz ha hb
      rw [hN]
      have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
      rcases hz with rfl | ⟨rfl, hx⟩
      · have k := slope_le_of_not_mem_two x y
        nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ -(3 * (x : ℝ) * y + 4 * y -
            2 * (x : ℝ) ^ 2 - 5 * (y : ℝ) ^ 2)),
          mul_nonneg hb (by positivity : (0 : ℝ) ≤ 2 * x + y)]
      · have k := slope_le_of_mem_two x y hx
        have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
        nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ -(2 * (x : ℝ) + 3 * (x : ℝ) * y -
            2 * (x : ℝ) ^ 2 + 2 * y - 5 * (y : ℝ) ^ 2)),
          mul_nonneg hb (by linarith : (0 : ℝ) ≤ 2 * (x - 1) + y)])
  have hPM := G.sumCost_le_mul_maxCost P
  rw [hN] at hPM
  linarith

/-- In a valid game with one player, `c_i(A) ≤ Max(P)`: the only deviation of the player to
`P_i` is the profile `P` itself. -/
theorem cost_le_of_one (G : Game) (h1 : G.numPlayers = 1) {A P : G.Profile}
    (hA : G.IsPureNash A) (hP : G.IsProfile P) (i : Fin G.numPlayers) :
    G.cost A i ≤ G.maxCost P := by
  have hdev : G.deviate A i (P i) = P := by
    funext j
    have : j = i := by
      have := j.isLt
      have := i.isLt
      ext
      omega
    subst this
    simp [Game.deviate]
  have := hA.2 i (P i) (hP i)
  rw [hdev] at this
  exact this.trans (G.cost_le_maxCost P i)

end LoopGT.AffineCongestion.SymmetricMaxCostExact
