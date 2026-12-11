module

public import LoopGT.Domains.BudgetAggregation.Claims.UnanimityRestoresPossibility.Rule

/-!
# Claim `unanimity_restores_possibility`: the `ℓ_2` norm

Any number of projects. Number them from `0`. The coordinate `k` of a division `p` is
`k p_k - (p_0 + ... + p_{k - 1})`: how much the project `k` gets above the average of the projects
before it, times `k`. The axes are orthogonal (`sum_sq_eq`). The outcome has in each coordinate the
smallest value that a voter reports. It is always a division (`exists_division`).
-/

@[expose] public section

namespace LoopGT.BudgetAggregation.UnanimityRestoresPossibility

open Environment Finset

/-! ## Sequences -/

/-- The squared length of `f`, in orthogonal coordinates. -/
theorem sum_sq_eq (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range N, f k ^ 2 = (∑ k ∈ range N, f k) ^ 2 / N +
      ∑ k ∈ range N, (k * f k - ∑ i ∈ range k, f i) ^ 2 / (k * (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    rw [sum_range_succ, ih, sum_range_succ (fun k => f k),
      sum_range_succ (fun k => ((k : ℝ) * f k - ∑ i ∈ range k, f i) ^ 2 / (k * (k + 1)))]
    generalize ∑ k ∈ range N, f k = T
    generalize ∑ k ∈ range N, ((k : ℝ) * f k - ∑ i ∈ range k, f i) ^ 2 / (k * (k + 1)) = S
    have h1 : (N : ℝ) ≠ 0 := by positivity
    have h2 : (N : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-! ## Divisions as sequences -/

/-- The shares of a division as a sequence. -/
noncomputable def seq {m : ℕ} (p : Division m) (k : ℕ) : ℝ :=
  if h : k < m then p.share ⟨k, h⟩ else 0

/-- The total share of the projects before `k`. -/
noncomputable def part {m : ℕ} (p : Division m) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, seq p i

/-- The coordinates of a division. -/
noncomputable def coordE {m : ℕ} (p : Division m) (k : Fin m) : ℝ :=
  k * p.share k - part p k

theorem seq_val {m : ℕ} (p : Division m) (k : Fin m) : seq p k = p.share k := by
  simp [seq]

theorem seq_nonneg {m : ℕ} (p : Division m) (k : ℕ) : 0 ≤ seq p k := by
  unfold seq
  split_ifs
  · exact p.share_nonneg _
  · exact le_rfl

theorem part_zero {m : ℕ} (p : Division m) : part p 0 = 0 := by
  simp [part]

theorem part_succ {m : ℕ} (p : Division m) (k : ℕ) : part p (k + 1) = part p k + seq p k :=
  sum_range_succ _ _

theorem part_all {m : ℕ} (p : Division m) : part p m = 1 := by
  rw [part, ← Fin.sum_univ_eq_sum_range, ← p.sum_share]
  exact sum_congr rfl fun k _ => seq_val p k

theorem part_le_one {m : ℕ} (p : Division m) {k : ℕ} (hk : k ≤ m) : part p k ≤ 1 := by
  rw [← part_all p]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i _ _ => seq_nonneg p i

theorem neg_one_le_coordE {m : ℕ} (p : Division m) (k : Fin m) : -1 ≤ coordE p k := by
  have h1 := part_le_one p k.2.le
  have h2 : 0 ≤ (k : ℝ) * p.share k := mul_nonneg (Nat.cast_nonneg _) (p.share_nonneg k)
  unfold coordE
  linarith

theorem sum_sq_diff {m : ℕ} (p q : Division m) :
    ∑ k, (p.share k - q.share k) ^ 2 =
      ∑ k : Fin m, (coordE p k - coordE q k) ^ 2 / ((k : ℝ) * (k + 1)) := by
  have h := sum_sq_eq (fun k => seq p k - seq q k) m
  have h0 : ∑ k ∈ range m, (seq p k - seq q k) = 0 := by
    rw [sum_sub_distrib]
    change part p m - part q m = 0
    rw [part_all, part_all, sub_self]
  rw [h0, zero_pow two_ne_zero, zero_div, zero_add, ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range] at h
  calc ∑ k, (p.share k - q.share k) ^ 2 = ∑ k : Fin m, (seq p k - seq q k) ^ 2 :=
        sum_congr rfl fun k _ => by rw [seq_val, seq_val]
    _ = _ := h
    _ = _ := sum_congr rfl fun k _ => by
        rw [sum_sub_distrib, seq_val, seq_val]
        unfold coordE part
        congr 2
        ring

theorem ext_coordE {m : ℕ} {p q : Division m} (h : coordE p = coordE q) : p = q := by
  have h1 := sum_sq_diff p q
  rw [h] at h1
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sum_const_zero] at h1
  rw [sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _] at h1
  ext k
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (h1 k (mem_univ k)))

/-- The coordinate-wise minimum of divisions is a division. -/
theorem exists_division {m : ℕ} (hm : 0 < m) {ι : Type*} (P : ι → Division m) (g : Fin m → ℝ)
    (hle : ∀ i k, g k ≤ coordE (P i) k) (hmem : ∀ k, ∃ i, coordE (P i) k = g k) :
    ∃ q, coordE q = g := by
  let e : ℕ → ℝ := fun k => if h : k < m then g ⟨k, h⟩ else 0
  have he : ∀ k : Fin m, e k = g k := fun k => by simp [e]
  -- `T k` will be the total share of the projects before `k`.
  let T : ℕ → ℝ := fun k => k * (1 / m - ∑ l ∈ Ico k m, e l / (l * (l + 1)))
  have hT0 : T 0 = 0 := by simp [T]
  have hTm : T m = 1 := by
    have : (m : ℝ) ≠ 0 := by positivity
    simp [T, this]
  have hstep : ∀ k, k < m → (k + 1) * T k = k * T (k + 1) - e k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · obtain ⟨i, hi⟩ := hmem ⟨0, hk⟩
      have h0 : e 0 = 0 := by
        rw [show e 0 = g ⟨0, hk⟩ from he ⟨0, hk⟩, ← hi]
        simp [coordE, part]
      rw [hT0, h0]
      simp
    · have h1 : (k : ℝ) ≠ 0 := by positivity
      have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
      simp only [T]
      rw [sum_eq_sum_Ico_succ_bot hk]
      push_cast
      field_simp
      ring
  have hpstep : ∀ (p : Division m) (k : Fin m),
      ((k : ℝ) + 1) * part p k = k * part p (k + 1) - coordE p k := by
    intro p k
    rw [part_succ, seq_val, coordE]
    ring
  have hge : ∀ i d k, k + d = m → part (P i) k ≤ T k := by
    intro i d
    induction d with
    | zero =>
      intro k hk
      obtain rfl : k = m := by omega
      rw [part_all, hTm]
    | succ d ih =>
      intro k hk
      have hkm : k < m := by omega
      have h1 := ih (k + 1) (by omega)
      have h2 := hstep k hkm
      have h3 := hpstep (P i) ⟨k, hkm⟩
      have h4 := hle i ⟨k, hkm⟩
      rw [← he] at h4
      have h5 : (k : ℝ) * part (P i) (k + 1) ≤ k * T (k + 1) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      have h6 : (0 : ℝ) < k + 1 := by positivity
      simp only at h3 h4
      nlinarith
  have hnonneg : ∀ k : Fin m, 0 ≤ T (k + 1) - T k := by
    intro k
    obtain ⟨i, hi⟩ := hmem k
    have h1 := hge i (m - (k + 1)) (k + 1) (by omega)
    have h2 := hstep k k.2
    have h3 := hpstep (P i) k
    have h4 := part_succ (P i) k
    rw [seq_val] at h4
    rw [he, ← hi] at h2
    have h5 : (0 : ℝ) < k + 1 := by positivity
    have h6 := (P i).share_nonneg k
    have h7 : ((k : ℝ) + 1) * (T (k + 1) - T k) = T (k + 1) + coordE (P i) k := by linarith
    have h8 : ((k : ℝ) + 1) * (P i).share k = part (P i) (k + 1) + coordE (P i) k := by
      rw [h4, coordE]
      ring
    have h9 : 0 ≤ ((k : ℝ) + 1) * (T (k + 1) - T k) := by
      rw [h7]
      have := mul_nonneg h5.le h6
      linarith
    exact nonneg_of_mul_nonneg_right h9 h5
  let q : Division m :=
    { share := fun k => T (k + 1) - T k
      share_nonneg := hnonneg
      sum_share := by
        rw [Fin.sum_univ_eq_sum_range (fun k => T (k + 1) - T k), sum_range_sub, hTm, hT0,
          sub_zero] }
  have hq : ∀ k ≤ m, part q k = T k := by
    intro k
    induction k with
    | zero => exact fun _ => by rw [part_zero, hT0]
    | succ k ih =>
      intro hk
      rw [part_succ, ih (by omega)]
      simp [seq, show k < m by omega, q]
  refine ⟨q, funext fun k => ?_⟩
  have h2 := hstep k k.2
  rw [he] at h2
  rw [coordE, hq k k.2.le]
  change (k : ℝ) * (T (k + 1) - T k) - T k = g k
  linarith

/-! ## The rule -/

theorem disutility_eq_of_isLp_two {E : Environment} (hE : E.IsLp 2) (p q : Division E.numProjects) :
    E.disutility p q = (∑ k, (p.share k - q.share k) ^ 2) ^ (1 / 2 : ℝ) := by
  rw [disutility, hE]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Real.rpow_two, sq_abs]
  rfl

theorem Btw.sq_le {a b c : ℝ} (h : Btw a b c) : (a - b) ^ 2 ≤ (a - c) ^ 2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

/-- The axes. -/
noncomputable def axesE {E : Environment} (hE : E.IsLp 2) : Axes E E.numProjects where
  coord := coordE
  inj _ _ h := ext_coordE h
  mono p q q' h := by
    rw [disutility_eq_of_isLp_two hE, disutility_eq_of_isLp_two hE, sum_sq_diff, sum_sq_diff]
    refine Real.rpow_le_rpow (sum_nonneg fun k _ => by positivity) ?_ (by norm_num)
    exact sum_le_sum fun k _ => div_le_div_of_nonneg_right (h k).sq_le (by positivity)

theorem exists_unanimousRule {E : Environment} (hV : E.Valid) (hE : E.IsLp 2) :
    ∃ A : E.Mechanism, IsUnanimousRule E A := by
  obtain ⟨A, hA, -⟩ := (axesE hE).exists_rule hV.numVoters_pos (fun _ => -1) fun P g hg => by
    have hle : ∀ i k, g k ≤ coordE (P i) k := by
      intro i k
      rcases (hg k).2.1 with h | h
      · exact h.trans (neg_one_le_coordE _ k)
      · exact h i
    refine exists_division hV.numProjects_pos P g hle fun k => ?_
    obtain ⟨i, hi⟩ := (hg k).1.2
    exact ⟨i, le_antisymm hi (hle i k)⟩
  exact ⟨A, hA⟩

end LoopGT.BudgetAggregation.UnanimityRestoresPossibility
