module

public import LoopGT.Domains.AffineCongestion.Claims.MaxCostStrategySizeUpper0
public import LoopGT.Domains.AffineCongestion.Claims.MaxCostStrategySizeUpper0.Count

/-!
# Solution `max_cost_strategy_size_upper_0`: proof

For every size `s ≥ 2`, every pure Nash equilibrium `A` and every profile `P` of a valid game with
`N` players whose strategies have at most `s` facilities satisfy

  `Max(A) ≤ exp(log (2s) * (4 + √(2 log N))) * Max(P)` (`maxCost_le`),

so `PoA(N, s) ≤ N^0 * e^{g N}` with `g N = log (2s) (4 + √(2 log N))`, which is `o(log N)`.

Write `M = Max(P) > 0`, `K = 2s` and `Y(t)` for the players of cost at least `t` at `A`. The
counting step of `Count.lean`, at `u = K^{j+1} M` and `t = K^{j+2} M`, gives
`K^j |Y(K^{j+2} M)| ≤ |Y(K^{j+1} M)|` (`step_K`), so
`K^{C(j, 2)} |Y(K^{j+1} M)| ≤ |Y(K M)| ≤ N` (`iterate`). With `m = ⌈√(2 log N)⌉ + 2`,
`K^{C(m, 2)} > N`, so `Y(K^{m+1} M)` is empty: every player of `A` pays at most
`K^{m+1} M ≤ e^{g N} M`. If `M = 0`, every facility of every `P_j` has `a_f = b_f = 0`, and
the deviation to `P_j` shows that every player of `A` pays `0`. The size `s` of the challenge
is replaced by `s + 2`, so that `K ≥ 4` and `log K ≥ 1`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.MaxCostStrategySizeUpper0

open Finset Filter

variable {G : Game}

/-- The counting step at `u = K^{j+1} M` and `t = K^{j+2} M`, `K = 2s`. -/
theorem step_K (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A) (hP : G.IsProfile P)
    {s : ℕ} (hs : ∀ i, ∀ S ∈ G.strategies i, S.card ≤ s) (hs1 : 1 ≤ s)
    (hM : 0 < G.maxCost P) (j : ℕ) :
    (2 * (s : ℝ)) ^ j * (above G A ((2 * (s : ℝ)) ^ (j + 2) * G.maxCost P)).card ≤
      (above G A ((2 * (s : ℝ)) ^ (j + 1) * G.maxCost P)).card := by
  set M := G.maxCost P
  set K : ℝ := 2 * (s : ℝ) with hK
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hKj : 1 ≤ K ^ j := one_le_pow₀ hK1
  have hKj1 : K ^ (j + 1) = K * K ^ j := by ring
  have hKj1' : 1 ≤ K ^ (j + 1) := one_le_pow₀ hK1
  have hKj2 : K ^ (j + 2) * M = 2 * s * (K ^ (j + 1) * M) := by rw [hK]; ring
  have h := step hG hA hP hs hs1 (u := K ^ (j + 1) * M) (t := K ^ (j + 2) * M)
    (le_mul_of_one_le_left hM.le hKj1') (mul_pos (by positivity) hM) (by
      rw [hKj2]
      have : 0 ≤ (s : ℝ) * M * (K ^ (j + 1) - 1) := by
        have : 0 ≤ K ^ (j + 1) - 1 := by linarith
        positivity
      nlinarith)
  set ct := ((above G A (K ^ (j + 2) * M)).card : ℝ)
  set cu := ((above G A (K ^ (j + 1) * M)).card : ℝ)
  have hct : 0 ≤ ct := Nat.cast_nonneg _
  have h' : (K ^ (j + 1) - 1) * ct ≤ s * cu := by
    have : M * ((K ^ (j + 1) - 1) * ct) ≤ M * (s * cu) :=
      calc M * ((K ^ (j + 1) - 1) * ct) = (K ^ (j + 1) * M - M) * ct := by ring
        _ ≤ s * M * cu := h
        _ = M * (s * cu) := by ring
    exact le_of_mul_le_mul_left this hM
  have hsK : (s : ℝ) * K ^ j ≤ K ^ (j + 1) - 1 := by
    rw [hKj1, hK]
    nlinarith
  have h'' : (s : ℝ) * (K ^ j * ct) ≤ s * cu := by
    have : (s : ℝ) * K ^ j * ct ≤ (K ^ (j + 1) - 1) * ct := mul_le_mul_of_nonneg_right hsK hct
    nlinarith
  exact le_of_mul_le_mul_left h'' (by linarith)

/-- The iterated step: `K^{C(j, 2)} |Y(K^{j+1} M)| ≤ |Y(K M)|`. -/
theorem iterate (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A) (hP : G.IsProfile P)
    {s : ℕ} (hs : ∀ i, ∀ S ∈ G.strategies i, S.card ≤ s) (hs1 : 1 ≤ s)
    (hM : 0 < G.maxCost P) (j : ℕ) :
    (2 * (s : ℝ)) ^ (j.choose 2) * (above G A ((2 * (s : ℝ)) ^ (j + 1) * G.maxCost P)).card ≤
      (above G A ((2 * (s : ℝ)) * G.maxCost P)).card := by
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hK0 : 0 ≤ 2 * (s : ℝ) := by linarith
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
    have h := step_K hG hA hP hs hs1 hM j
    calc (2 * (s : ℝ)) ^ j * (2 * (s : ℝ)) ^ (j.choose 2) *
          (above G A ((2 * (s : ℝ)) ^ (j + 1 + 1) * G.maxCost P)).card
        = (2 * (s : ℝ)) ^ (j.choose 2) * ((2 * (s : ℝ)) ^ j *
          (above G A ((2 * (s : ℝ)) ^ (j + 2) * G.maxCost P)).card) := by ring
      _ ≤ (2 * (s : ℝ)) ^ (j.choose 2) *
          (above G A ((2 * (s : ℝ)) ^ (j + 1) * G.maxCost P)).card :=
          mul_le_mul_of_nonneg_left h (pow_nonneg hK0 _)
      _ ≤ _ := ih

/-- `1 ≤ log K` for `K ≥ 4`. -/
theorem one_le_log {K : ℝ} (hK : 4 ≤ K) : 1 ≤ Real.log K := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- The bound of the solution, for strategies of at most `s ≥ 2` facilities. -/
theorem maxCost_le (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A) (hP : G.IsProfile P)
    {s : ℕ} (hs : ∀ i, ∀ S ∈ G.strategies i, S.card ≤ s) (hs2 : 2 ≤ s) :
    G.maxCost A ≤
      Real.exp (Real.log (2 * (s : ℝ)) * (4 + Real.sqrt (2 * Real.log G.numPlayers))) *
        G.maxCost P := by
  have hne : Nonempty (Fin G.numPlayers) := ⟨⟨0, hG.numPlayers_pos⟩⟩
  have hM0 : 0 ≤ G.maxCost P := maxCost_nonneg hG P
  rcases hM0.eq_or_lt with hM | hM
  · -- `Max(P) = 0`
    rw [← hM, mul_zero]
    refine ciSup_le fun j => (cost_le_dev hG hA hP j).trans ?_
    refine Finset.sum_nonpos fun f hf => ?_
    have h1 := coeff_le hG P hf
    have h2 := one_le_load P hf
    have ha := hG.slope_nonneg f
    have hb := hG.intercept_nonneg f
    rw [← hM] at h1 ⊢
    have ha0 : G.slope f = 0 := by nlinarith
    have hb0 : G.intercept f = 0 := by rw [ha0] at h1; linarith
    simp [Game.latency, ha0, hb0]
  · set M := G.maxCost P
    set N := G.numPlayers with hNdef
    set K : ℝ := 2 * (s : ℝ) with hK
    have hs2' : (2 : ℝ) ≤ s := by exact_mod_cast hs2
    have hK4 : 4 ≤ K := by rw [hK]; linarith
    have hlogK : 1 ≤ Real.log K := one_le_log hK4
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hG.numPlayers_pos
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
    set x := Real.sqrt (2 * Real.log N) with hx
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hx2 : x ^ 2 = 2 * Real.log N := Real.sq_sqrt (by linarith)
    set m := ⌈x⌉₊ + 2 with hm
    have hceil : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    have hceil' : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have hmR : (m : ℝ) = ⌈x⌉₊ + 2 := by rw [hm]; push_cast; ring
    -- `N < K^{C(m, 2)}`
    have hbig : (N : ℝ) < K ^ (m.choose 2) := by
      have hch : ((m.choose 2 : ℕ) : ℝ) = m * (m - 1) / 2 := Nat.cast_choose_two ℝ m
      have hlt : Real.log N < (m.choose 2 : ℕ) * Real.log K := by
        rw [hch, hmR]
        have : x ^ 2 < (⌈x⌉₊ + 2) * (⌈x⌉₊ + 2 - 1) := by nlinarith
        have hc0 : (0 : ℝ) ≤ (⌈x⌉₊ : ℝ) := Nat.cast_nonneg _
        have hpos : 0 ≤ ((⌈x⌉₊ : ℝ) + 2) * (⌈x⌉₊ + 2 - 1) / 2 := by nlinarith
        nlinarith
      rw [← Real.log_pow] at hlt
      exact (Real.log_lt_log_iff (by linarith) (pow_pos (by linarith) _)).1 hlt
    -- every player pays at most `K^{m+1} M`
    have hall : ∀ j, G.cost A j ≤ K ^ (m + 1) * M := by
      intro j
      by_contra hj
      push Not at hj
      have hmem : j ∈ above G A (K ^ (m + 1) * M) := by
        unfold above
        simp [hj.le]
      have hc1 : (1 : ℝ) ≤ (above G A (K ^ (m + 1) * M)).card := by
        have : 1 ≤ (above G A (K ^ (m + 1) * M)).card := Finset.card_pos.2 ⟨j, hmem⟩
        exact_mod_cast this
      have hit := iterate hG hA hP hs (by omega) hM m
      have hcN : ((above G A (K * M)).card : ℝ) ≤ N := by
        have : (above G A (K * M)).card ≤ N := by
          refine (Finset.card_le_univ _).trans ?_
          simp [hNdef]
        exact_mod_cast this
      have hKpos : 0 ≤ K ^ (m.choose 2) := by positivity
      have : K ^ (m.choose 2) ≤ N := by nlinarith
      linarith
    have hA' : G.maxCost A ≤ K ^ (m + 1) * M := ciSup_le hall
    refine hA'.trans (mul_le_mul_of_nonneg_right ?_ hM.le)
    have hKe : K ^ (m + 1) = Real.exp (((m + 1 : ℕ) : ℝ) * Real.log K) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [hKe]
    refine Real.exp_le_exp.2 ?_
    have : ((m + 1 : ℕ) : ℝ) ≤ 4 + x := by
      push_cast
      rw [hmR]
      linarith
    nlinarith

/-- `g N = c (4 + √(2 log N))` is `o(log N)`. -/
theorem isLittleOLog (c : ℝ) :
    Challenges.MaxCostStrategySize.IsLittleOLog
      (fun n : ℕ => c * (4 + Real.sqrt (2 * Real.log n))) := by
  unfold Challenges.MaxCostStrategySize.IsLittleOLog
  have h : Tendsto (fun L : ℝ => c * (4 + Real.sqrt (2 * L)) / L) atTop (nhds 0) := by
    have hlim : Tendsto (fun L : ℝ => c * (4 * L⁻¹ + Real.sqrt (2 * L⁻¹))) atTop
        (nhds (c * (4 * 0 + Real.sqrt (2 * 0)))) :=
      ((tendsto_inv_atTop_zero.const_mul 4).add
        ((tendsto_inv_atTop_zero.const_mul 2).sqrt)).const_mul c
    simp only [mul_zero, Real.sqrt_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hsq : Real.sqrt (2 * L) = Real.sqrt (2 * L⁻¹) * L := by
      have : 2 * L = (2 * L⁻¹) * (L * L) := by field_simp
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hL.le]
    rw [hsq]
    field_simp
  exact h.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem solution : Stmt_solution := by
  unfold Stmt_solution Challenges.MaxCostStrategySize.upper
  intro s
  refine ⟨fun n : ℕ => Real.log (2 * ((s + 2 : ℕ) : ℝ)) * (4 + Real.sqrt (2 * Real.log n)),
    isLittleOLog _, ?_, ?_⟩
  · norm_num [Challenges.MaxCostStrategySize.upperBaseline]
  · intro G hG hS hex
    have hG' : Game.Valid G := hG
    obtain ⟨A, hA, P, hP, hlt⟩ := hex
    have hs' : ∀ i, ∀ S ∈ G.strategies i, S.card ≤ s + 2 :=
      fun i S hS' => (hS i S hS').trans (by omega)
    have := maxCost_le hG' hA hP hs' (by omega)
    simp only [Rat.cast_zero, Real.rpow_zero, one_mul] at hlt
    push_cast at hlt this
    linarith

end LoopGT.AffineCongestion.MaxCostStrategySizeUpper0
