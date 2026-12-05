module

public import LoopGT.Domains.PollutionShapley.Claims.ShapleySidePayments

/-!
# Claim `shapley_side_payments`: the function `D_n`

Real analysis of `transferIndex n = D_n`, for `n ≥ 2`:

* `D_n(x) = 0` for `x ≤ 1`;
* `D_n(x) = -n (8n - 7) / 12` for `x ≥ n`;
* `D_n(y) - D_n(x) ≤ -(n / 2) (y - x)` for `1 ≤ x ≤ y ≤ n`, since
  `g(y, k) - g(x, k) ≤ (y² - x²) / 2`;
* hence `D_n` is antitone on `[0, ∞)`, strictly between two points whose interval meets `(1, n)`;
* bounds on `[1, n]`: `x - 1/2 - (n / 2) (x - 1) - x² / 2 ≤ D_n(x) ≤ -(n / 2) (x - 1)`, from
  `x - 1/2 ≤ g(x, k) ≤ x² / 2` for `x ≥ 1`, `k ≥ 1`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.ShapleySidePayments

theorem kink_of_le {x k : ℝ} (h : x ≤ k) : kink x k = x ^ 2 / 2 := by
  simp [kink, max_eq_right (sub_nonpos.mpr h)]

theorem kink_of_ge {x k : ℝ} (h : k ≤ x) : kink x k = k * x - k ^ 2 / 2 := by
  rw [kink, max_eq_left (sub_nonneg.mpr h)]
  ring

theorem kink_le (x k : ℝ) : kink x k ≤ x ^ 2 / 2 := by
  have := sq_nonneg (max (x - k) 0)
  unfold kink
  linarith

theorem kink_sub_le {x y k : ℝ} (hxy : x ≤ y) : kink y k - kink x k ≤ (y ^ 2 - x ^ 2) / 2 := by
  have h0 : 0 ≤ max (x - k) 0 := le_max_right _ _
  have h1 : max (x - k) 0 ≤ max (y - k) 0 := max_le_max (by linarith) le_rfl
  have : (max (x - k) 0) ^ 2 ≤ (max (y - k) 0) ^ 2 := pow_le_pow_left₀ h0 h1 2
  unfold kink
  linarith

theorem kink_ge {x k : ℝ} (hx : 1 ≤ x) (hk : 1 ≤ k) : x - 1 / 2 ≤ kink x k := by
  rcases le_total x k with h | h
  · rw [kink_of_le h]
    nlinarith [sq_nonneg (x - 1)]
  · rw [kink_of_ge h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h)]

theorem card_Ico_one {n : ℕ} (hn : 1 ≤ n) : ((Finset.Ico 1 n).card : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.card_Ico, Nat.cast_sub hn, Nat.cast_one]

theorem sum_Ico_kink_lin (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) * x - (k : ℝ) ^ 2 / 2) =
      x * (n : ℝ) * ((n : ℝ) - 1) / 2 - ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 12 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Finset.sum_Ico_succ_top hm, ih]
      push_cast
      ring

theorem sum_kink_sub_le {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hxy : x ≤ y) :
    (∑ k ∈ Finset.Ico 1 n, kink y k) - (∑ k ∈ Finset.Ico 1 n, kink x k) ≤
      ((n : ℝ) - 1) * ((y ^ 2 - x ^ 2) / 2) := by
  rw [← Finset.sum_sub_distrib]
  calc ∑ k ∈ Finset.Ico 1 n, (kink y k - kink x k)
      ≤ ∑ _k ∈ Finset.Ico 1 n, (y ^ 2 - x ^ 2) / 2 :=
        Finset.sum_le_sum fun k _ => kink_sub_le hxy
    _ = ((n : ℝ) - 1) * ((y ^ 2 - x ^ 2) / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_Ico_one hn]

theorem transferIndex_of_le_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ≤ 1) :
    transferIndex n x = 0 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsum : ∑ k ∈ Finset.Ico 1 n, kink x k = ((n : ℝ) - 1) * (x ^ 2 / 2) := by
    rw [Finset.sum_congr rfl (g := fun _ => x ^ 2 / 2), Finset.sum_const, nsmul_eq_mul,
      card_Ico_one (by omega)]
    intro k hk
    have : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    exact kink_of_le (by linarith)
  rw [transferIndex, hsum, max_eq_right (by linarith), min_eq_left (by linarith)]
  field_simp
  ring

theorem transferIndex_of_ge {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : (n : ℝ) ≤ x) :
    transferIndex n x = -((n : ℝ) * (8 * (n : ℝ) - 7)) / 12 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsum : ∑ k ∈ Finset.Ico 1 n, kink x k =
      x * (n : ℝ) * ((n : ℝ) - 1) / 2 - ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 12 := by
    rw [← sum_Ico_kink_lin]
    refine Finset.sum_congr rfl fun k hk => ?_
    have : (k : ℝ) < n := by exact_mod_cast (Finset.mem_Ico.mp hk).2
    exact kink_of_ge (by linarith)
  rw [transferIndex, hsum, max_eq_left (by linarith), min_eq_right hx]
  field_simp
  ring

theorem transferIndex_sub_le {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ (n : ℝ)) :
    transferIndex n y - transferIndex n x ≤ -((n : ℝ) / 2) * (y - x) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs := sum_kink_sub_le (n := n) (by omega) hxy
  have hdiv : (∑ k ∈ Finset.Ico 1 n, kink y k) / ((n : ℝ) - 1) -
      (∑ k ∈ Finset.Ico 1 n, kink x k) / ((n : ℝ) - 1) ≤ (y ^ 2 - x ^ 2) / 2 := by
    rw [← sub_div, div_le_iff₀ hpos]
    linarith
  simp only [transferIndex]
  rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_left hy,
    min_eq_left (by linarith)]
  nlinarith

theorem transferIndex_clamp {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    transferIndex n x = transferIndex n (min (max x 1) n) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_total x 1 with h | h
  · rw [max_eq_right h, min_eq_left (by linarith), transferIndex_of_le_one hn h,
      transferIndex_of_le_one hn le_rfl]
  rcases le_total (n : ℝ) x with h' | h'
  · rw [max_eq_left h, min_eq_right h', transferIndex_of_ge hn h', transferIndex_of_ge hn le_rfl]
  · rw [max_eq_left h, min_eq_left h']

theorem transferIndex_le_of_le {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hxy : x ≤ y) :
    transferIndex n y ≤ transferIndex n x := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [transferIndex_clamp hn x, transferIndex_clamp hn y]
  have h1 : 1 ≤ min (max x 1) (n : ℝ) := le_min (le_max_right _ _) (by linarith)
  have h12 : min (max x 1) (n : ℝ) ≤ min (max y 1) n :=
    min_le_min (max_le_max hxy le_rfl) le_rfl
  have := transferIndex_sub_le hn h1 h12 (min_le_right _ _)
  nlinarith

theorem transferIndex_lt_of_lt {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hxy : x < y)
    (hxn : x < (n : ℝ)) (hy : 1 < y) :
    transferIndex n y < transferIndex n x := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [transferIndex_clamp hn x, transferIndex_clamp hn y]
  have h1 : 1 ≤ min (max x 1) (n : ℝ) := le_min (le_max_right _ _) (by linarith)
  have h12 : min (max x 1) (n : ℝ) < min (max y 1) n := by
    rw [min_eq_left (max_le hxn.le (by linarith)), max_eq_left hy.le]
    exact max_lt (lt_min hxy hxn) (lt_min hy (by linarith))
  have := transferIndex_sub_le hn h1 h12.le (min_le_right _ _)
  nlinarith

theorem transferIndex_antitone {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (_hx : 0 ≤ x) (hxy : x ≤ y) :
    transferIndex n y ≤ transferIndex n x := by
  exact transferIndex_le_of_le hn hxy

theorem transferIndex_strict {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (_hx : 0 ≤ x) (hxy : x < y)
    (hxn : x < (n : ℝ)) (hy : 1 < y) :
    transferIndex n y < transferIndex n x := by
  exact transferIndex_lt_of_lt hn hxy hxn hy

/-- `D_n(x) = D_n(y)` for `0 ≤ x, y` if and only if both are at most `1`, or both are at least
`n`, or `x = y`. -/
theorem transferIndex_eq_iff {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    transferIndex n x = transferIndex n y ↔
      (x ≤ 1 ∧ y ≤ 1) ∨ ((n : ℝ) ≤ x ∧ (n : ℝ) ≤ y) ∨ x = y := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · intro h
    rcases lt_trichotomy x y with hlt | heq | hgt
    · by_cases hxn : x < n
      · by_cases hy1 : 1 < y
        · exact absurd h (transferIndex_lt_of_lt hn hlt hxn hy1).ne'
        · left; constructor <;> linarith
      · right; left; constructor <;> linarith
    · exact Or.inr (Or.inr heq)
    · by_cases hyn : y < n
      · by_cases hx1 : 1 < x
        · exact absurd h (transferIndex_lt_of_lt hn hgt hyn hx1).ne
        · left; constructor <;> linarith
      · right; left; constructor <;> linarith
  · rintro (⟨h1, h1'⟩ | ⟨h1, h1'⟩ | rfl)
    · rw [transferIndex_of_le_one hn h1, transferIndex_of_le_one hn h1']
    · rw [transferIndex_of_ge hn h1, transferIndex_of_ge hn h1']
    · rfl

theorem transferIndex_nonpos {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    transferIndex n x ≤ 0 := by
  rw [← transferIndex_of_le_one hn (zero_le_one' ℝ)]
  exact transferIndex_le_of_le hn hx

theorem transferIndex_ge_of_mem {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 1 ≤ x) (hxn : x ≤ (n : ℝ)) :
    x - 1 / 2 - (n : ℝ) / 2 * (x - 1) - x ^ 2 / 2 ≤ transferIndex n x := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs : ((n : ℝ) - 1) * (x - 1 / 2) ≤ ∑ k ∈ Finset.Ico 1 n, kink x k := by
    rw [← card_Ico_one (by omega), ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk => kink_ge hx ?_
    exact_mod_cast (Finset.mem_Ico.mp hk).1
  have : x - 1 / 2 ≤ (∑ k ∈ Finset.Ico 1 n, kink x k) / ((n : ℝ) - 1) := by
    rw [le_div_iff₀ hpos]
    linarith
  rw [transferIndex, max_eq_left (by linarith), min_eq_left hxn]
  linarith

theorem transferIndex_le_of_mem {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 1 ≤ x) (hxn : x ≤ (n : ℝ)) :
    transferIndex n x ≤ -((n : ℝ) / 2) * (x - 1) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs : ∑ k ∈ Finset.Ico 1 n, kink x k ≤ ((n : ℝ) - 1) * (x ^ 2 / 2) := by
    rw [← card_Ico_one (by omega), ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k _ => kink_le x k
  have : (∑ k ∈ Finset.Ico 1 n, kink x k) / ((n : ℝ) - 1) ≤ x ^ 2 / 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  rw [transferIndex, max_eq_left (by linarith), min_eq_left hxn]
  linarith

theorem transferIndex_five : transferIndex 5 (7 / 3) = -257 / 72 := by
  simp only [transferIndex, Finset.sum_Ico_succ_top (by norm_num : 1 ≤ 4),
    Finset.sum_Ico_succ_top (by norm_num : 1 ≤ 3), Finset.sum_Ico_succ_top (by norm_num : 1 ≤ 2),
    Finset.sum_Ico_succ_top (by norm_num : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty]
  norm_num [kink, max_def, min_def]

/-- For at most four players, `min(x, n)² / 2 + (1 - 1/n) D_n(x) ≥ 0` for every `x ≥ 0`. -/
theorem idp_floor_nonneg {n : ℕ} (hn : 2 ≤ n) (hn4 : n ≤ 4) {x : ℝ} (_hx : 0 ≤ x) :
    0 ≤ (min x n) ^ 2 / 2 + (1 - 1 / (n : ℝ)) * transferIndex n x := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_total x 1 with h | h
  · rw [transferIndex_of_le_one hn h, mul_zero, add_zero]
    positivity
  rcases le_total (n : ℝ) x with h' | h'
  · rw [transferIndex_of_ge hn h', min_eq_right h']
    interval_cases n <;> norm_num
  · have hL := transferIndex_ge_of_mem hn h h'
    have hc : 0 ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    have := mul_le_mul_of_nonneg_left hL hc
    rw [min_eq_left h']
    interval_cases n <;> norm_num at this ⊢ <;> nlinarith [sq_nonneg (x - 3), sq_nonneg (x - 1)]

end LoopGT.PollutionShapley.ShapleySidePayments
