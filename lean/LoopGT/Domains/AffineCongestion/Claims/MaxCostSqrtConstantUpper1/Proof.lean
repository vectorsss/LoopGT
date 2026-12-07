module

public import LoopGT.Domains.AffineCongestion.Claims.MaxCostSqrtConstantUpper1
public import LoopGT.Domains.AffineCongestion.Lemmas.UpperBounds

/-!
# Solution `max_cost_sqrt_constant_upper_1`: proof

Every pure Nash equilibrium `A` and every profile `P` of a valid game with `N` players satisfy
`Max(A) ≤ (√N + 2) Max(P)` (`maxCost_le`). So the statement holds with the constant error term
`g N = 2`, which is `o(√N)`, and `1 < √(5/2)`.

Write `x_e` and `y_e` for the loads of `A` and `P`, `a_e`, `b_e` for the coefficients,
`M = Max(P)` and `λ = 2√N`. Fix a player `i` and let `T = ∑_{e ∈ P_i} a_e x_e`. The deviation of
`i` to `P_i` gives `c_i(A) ≤ c_i(P) + T ≤ M + T`. Every player's deviation to its strategy in `P`,
summed, gives `Sum(A) ≤ ∑_e y_e f_e(x_e + 1)`. Facility by facility (`edge_le`),

  `y f_e(x + 1) - x f_e(x) + [e ∈ P_i] λ a x ≤ y f_e(y) + [e ∈ P_i] a ((λ/2 + 1/4) y + λ²/4)`:

off `P_i` this is `x² - xy + y² - y ≥ 0` for natural numbers (`key_nat`), on `P_i` it is
`(x - (y + λ)/2)² + 3/4 (y² - y) ≥ 0`. Summed, with `∑_{e ∈ P_i} a_e y_e ≤ M`,
`∑_{e ∈ P_i} a_e ≤ M` and `Sum(P) ≤ N M`, this is
`λ T ≤ N M + (λ/2 + 1/4) M + λ²/4 M`, so `T ≤ (√N + 5/8) M` and `c_i(A) ≤ (√N + 2) M`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.MaxCostSqrtConstantUpper1

open Finset
open LoopGT.AffineCongestion.Challenges.MaxCostSqrtConstant

/-- `x² - xy + y² - y ≥ 0` for natural numbers `x`, `y`, in the form `xy + y ≤ x² + y²`. -/
theorem key_nat (x y : ℕ) : (x : ℝ) * y + y ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  rcases Nat.lt_or_ge y 2 with hy | hy
  · interval_cases y
    · simp
    · rcases Nat.eq_zero_or_pos x with h | h
      · subst h
        simp
      · have h1 : (1 : ℝ) ≤ x := by exact_mod_cast h
        push_cast
        nlinarith
  · have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
    nlinarith [sq_nonneg (2 * (x : ℝ) - y)]

/-- The inequality of one facility, with `x = n_e(A)`, `y = n_e(P)`, `l ≥ 0`. -/
theorem edge_le (G : Game) (hG : G.Valid) (A P : G.Profile) (S : Finset (Fin G.numFacilities))
    (l : ℝ) (e : Fin G.numFacilities) :
    (G.load P e : ℝ) * G.latency e (G.load A e + 1) - G.load A e * G.latency e (G.load A e) +
        (if e ∈ S then l * (G.slope e * G.load A e) else 0) ≤
      (G.load P e : ℝ) * G.latency e (G.load P e) +
        (if e ∈ S then (l / 2 + 1 / 4) * (G.slope e * G.load P e) + l ^ 2 / 4 * G.slope e
          else 0) := by
  have ha := hG.slope_nonneg e
  have hb := hG.intercept_nonneg e
  set x : ℕ := G.load A e
  set y : ℕ := G.load P e
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have hyy : (y : ℝ) ≤ (y : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.le_mul_self y
  unfold Game.latency
  push_cast
  split_ifs
  · nlinarith [mul_nonneg ha (sq_nonneg ((x : ℝ) - (y + l) / 2)),
      mul_nonneg ha (sub_nonneg.2 hyy), mul_nonneg hb hx]
  · nlinarith [mul_le_mul_of_nonneg_left (key_nat x y) ha, mul_nonneg hb hx]

/-- On a valid game with `N` players, every pure Nash equilibrium `A` and every profile `P`
satisfy `Max(A) ≤ (√N + 2) Max(P)`. -/
theorem maxCost_le {G : Game} (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A)
    (hP : G.IsProfile P) :
    G.maxCost A ≤ (Real.sqrt G.numPlayers + 2) * G.maxCost P := by
  set M := G.maxCost P with hM
  set s := Real.sqrt (G.numPlayers : ℝ) with hsdef
  have hN : (1 : ℝ) ≤ G.numPlayers := by exact_mod_cast hG.numPlayers_pos
  have hs2 : s ^ 2 = G.numPlayers := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := by
    rw [hsdef]
    exact Real.one_le_sqrt.2 hN
  have hM0 : 0 ≤ M := G.maxCost_nonneg hG P
  -- Every player deviates to its strategy in `P`.
  have hSum : G.sumCost A ≤ ∑ e, (G.load P e : ℝ) * G.latency e (G.load A e + 1) := by
    calc G.sumCost A = ∑ i, G.cost A i := rfl
      _ ≤ ∑ i, ∑ e ∈ P i, G.latency e (G.load A e + 1) :=
          Finset.sum_le_sum fun i _ =>
            (hA.2 i (P i) (hP i)).trans (G.cost_deviate_le hG A i (P i))
      _ = _ := G.sum_sum_mem_eq P _
  have hPM := G.sumCost_le_mul_maxCost P
  refine G.maxCost_le hG fun i => ?_
  have hc := G.cost_le_cost_add hG hA hP i
  have hcP : G.cost P i ≤ M := G.cost_le_maxCost P i
  have h1 := G.sum_slope_le_cost hG P i
  have hay : ∑ e ∈ P i, G.slope e * G.load P e ≤ G.cost P i := by
    unfold Game.cost
    refine Finset.sum_le_sum fun e _ => ?_
    have := hG.intercept_nonneg e
    unfold Game.latency
    linarith
  set l : ℝ := 2 * s with hl
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ (univ : Finset (Fin G.numFacilities))) =>
    edge_le G hG A P (P i) l e
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_mem, Finset.sum_ite_mem, univ_inter, ← G.sumCost_eq A, ← G.sumCost_eq P,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  set T := ∑ e ∈ P i, G.slope e * (G.load A e : ℝ) with hT
  -- `2 s T ≤ N M + (s + 1/4) M + s² M`.
  have hT2 : 2 * s * T ≤ 2 * s * ((s + 5 / 8) * M) := by
    have hB : (l / 2 + 1 / 4) * ∑ e ∈ P i, G.slope e * G.load P e ≤ (s + 1 / 4) * M := by
      rw [hl]
      have : (2 * s / 2 + 1 / 4) = s + 1 / 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hay.trans hcP) (by linarith)
    have hC : l ^ 2 / 4 * ∑ e ∈ P i, G.slope e ≤ s ^ 2 * M := by
      rw [hl]
      have : (2 * s) ^ 2 / 4 = s ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (h1.trans hcP) (sq_nonneg s)
    have hPM' : G.sumCost P ≤ s ^ 2 * M := by rw [hs2]; exact hPM
    have hlT : l * T = 2 * s * T := by rw [hl]
    nlinarith
  have hT' : T ≤ (s + 5 / 8) * M := le_of_mul_le_mul_left hT2 (by linarith)
  nlinarith

/-- A constant error term is `o(√N)`. -/
theorem isLittleOSqrt_const (c : ℝ) : IsLittleOSqrt fun _ => c := by
  have h : Filter.Tendsto (fun N : ℕ => Real.sqrt N) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 := (h.inv_tendsto_atTop).const_mul c
  rw [mul_zero] at h2
  refine h2.congr fun N => ?_
  simp [div_eq_mul_inv]

theorem solution : Stmt_solution := by
  refine ⟨fun _ => 2, isLittleOSqrt_const 2, ?_, ?_⟩
  · show ((1 : ℚ) : ℝ) < Real.sqrt (5 / 2)
    rw [Rat.cast_one, Real.lt_sqrt (by norm_num)]
    norm_num
  · intro G hG _ hex
    obtain ⟨A, hA, P, hP, hlt⟩ := hex
    have := maxCost_le hG hA hP
    simp only [Rat.cast_one, one_mul] at hlt
    linarith

end LoopGT.AffineCongestion.MaxCostSqrtConstantUpper1
