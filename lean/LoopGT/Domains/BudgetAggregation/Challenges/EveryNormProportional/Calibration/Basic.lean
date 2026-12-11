module

public import LoopGT.Domains.BudgetAggregation.Challenges.EveryNormProportional.Calibration
public import LoopGT.Domains.BudgetAggregation.Lemmas.Geometry

/-!
# Calibration of `every_norm_proportional`: distances and medians

The distances of the environments `taxicab` and `skew`, and the two medians on the line that the
mechanisms of the calibration are made of: the median of two numbers and a constant, and the
uniform median of three numbers.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.EveryNormProportional.Calibration

open LoopGT.BudgetAggregation Environment

/-! ## Divisions of two and of three projects -/

theorem sum_two (p : Division 2) : p.share 0 + p.share 1 = 1 := by
  rw [← Fin.sum_univ_two]
  exact p.sum_share

theorem sum_three (p : Division 3) : p.share 0 + p.share 1 + p.share 2 = 1 := by
  rw [← Fin.sum_univ_three]
  exact p.sum_share

theorem share_le_one {m : ℕ} (p : Division m) (j : Fin m) : p.share j ≤ 1 := by
  rw [← p.sum_share]
  exact Finset.single_le_sum (fun k _ => p.share_nonneg k) (Finset.mem_univ j)

/-- The division of two projects with the shares `x` and `1 - x`. -/
def ofShare (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Division 2 where
  share := ![x, 1 - x]
  share_nonneg j := by
    fin_cases j
    · exact h0
    · exact sub_nonneg.mpr h1
  sum_share := by
    rw [Fin.sum_univ_two]
    exact add_sub_cancel x 1

/-- The division of three projects with the shares `a`, `b` and `1 - a - b`. -/
def ofShares (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ 1) : Division 3 where
  share := ![a, b, 1 - a - b]
  share_nonneg j := by
    fin_cases j
    · exact ha
    · exact hb
    · change 0 ≤ 1 - a - b
      linarith
  sum_share := by
    rw [Fin.sum_univ_three]
    change a + b + (1 - a - b) = 1
    ring

theorem share_add_share_le (p : Division 3) : p.share 0 + p.share 1 ≤ 1 := by
  linarith [sum_three p, p.share_nonneg 2]

theorem eq_of_shares {p q : Division 3} (h0 : p.share 0 = q.share 0) (h1 : p.share 1 = q.share 1) :
    p = q := by
  have hp := sum_three p
  have hq := sum_three q
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · change p.share 2 = q.share 2
    linarith

/-- A share of a unit division is `0` or `1`. -/
theorem unitDivision_share {m : ℕ} (j k : Fin m) :
    (unitDivision j).share k = 0 ∨ (unitDivision j).share k = 1 := by
  change (if k = j then (1 : ℝ) else 0) = 0 ∨ (if k = j then (1 : ℝ) else 0) = 1
  split_ifs <;> simp

/-! ## The environments -/

theorem skew_disutility (n : ℕ) (p q : Division 3) :
    (skew n).disutility p q = |p.share 0 - q.share 0| + |p.share 1 - q.share 1| := rfl

theorem skew_valid {n : ℕ} (hn : 0 < n) : (skew n).Valid := by
  refine ⟨hn, three_pos, fun v h => ?_⟩
  have h0 : |v.1 0| + |v.1 1| = 0 := h
  have h1 : v.1 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (v.1 0), abs_nonneg (v.1 1)])
  have h2 : v.1 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (v.1 0), abs_nonneg (v.1 1)])
  have h3 : v.1 0 + v.1 1 + v.1 2 = 0 := by
    rw [← Fin.sum_univ_three]
    exact sum_eq_zero_of_mem_diffSpace v.2
  ext j
  change Fin 3 at j
  fin_cases j
  · exact h1
  · exact h2
  · change v.1 2 = 0
    linarith

theorem taxicab_norm (n m : ℕ) (v : diffSpace m) : (taxicab n m).norm v = ∑ j, |v.1 j| := by
  change ‖(WithLp.toLp 1 v.1 : PiLp 1 fun _ : Fin m => ℝ)‖ = _
  rw [PiLp.norm_eq_of_L1]
  rfl

theorem taxicab_disutility (n m : ℕ) (p q : Division m) :
    (taxicab n m).disutility p q = ∑ j, |p.share j - q.share j| :=
  taxicab_norm n m _

theorem taxicab_valid {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : (taxicab n m).Valid := by
  refine ⟨hn, hm, fun v h => ?_⟩
  rw [taxicab_norm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _] at h
  ext j
  exact abs_eq_zero.mp (h j (Finset.mem_univ j))

theorem taxicab_disutility_two (n : ℕ) (p q : Division 2) :
    (taxicab n 2).disutility p q = 2 * |p.share 0 - q.share 0| := by
  rw [taxicab_disutility, Fin.sum_univ_two]
  have h : p.share 1 - q.share 1 = -(p.share 0 - q.share 0) := by
    linarith [sum_two p, sum_two q]
  rw [h, abs_neg]
  ring

theorem taxicab_disutility_three (n : ℕ) (p q : Division 3) :
    (taxicab n 3).disutility p q =
      |p.share 0 - q.share 0| + |p.share 1 - q.share 1| + |p.share 2 - q.share 2| := by
  rw [taxicab_disutility, Fin.sum_univ_three]

/-! ## Medians -/

/-- If the number `x` is cut off at `l` and at `h`, no other number in its place comes closer to
`x`. -/
theorem abs_sub_clamp_le (l h x x' : ℝ) :
    |x - max l (min x h)| ≤ |x - max l (min x' h)| := by
  rcases max_cases l (min x h) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases max_cases l (min x' h) with ⟨e', _⟩ | ⟨e', _⟩ <;>
    rcases min_cases x h with ⟨f, _⟩ | ⟨f, _⟩ <;>
    rcases min_cases x' h with ⟨f', _⟩ | ⟨f', _⟩ <;>
    rw [e, e'] <;>
    simp only [f, f'] at * <;>
    rcases abs_cases (x - l) with ⟨g, _⟩ | ⟨g, _⟩ <;>
    rcases abs_cases (x - h) with ⟨g', _⟩ | ⟨g', _⟩ <;>
    rcases abs_cases (x - x') with ⟨g'', _⟩ | ⟨g'', _⟩ <;>
    simp only [sub_self, abs_zero, g, g', g''] <;>
    linarith

/-- The median of `x`, `y` and `c`. -/
def med (c x y : ℝ) : ℝ := max (min y c) (min x (max y c))

theorem le_med_iff (c x y s : ℝ) :
    s ≤ med c x y ↔ (s ≤ x ∧ s ≤ y) ∨ (s ≤ x ∧ s ≤ c) ∨ (s ≤ y ∧ s ≤ c) := by
  simp only [med, le_max_iff, le_min_iff]
  tauto

theorem med_comm (c x y : ℝ) : med c x y = med c y x := by
  refine eq_of_forall_le_iff fun s => ?_
  rw [le_med_iff, le_med_iff]
  tauto

theorem abs_sub_med_le (c x x' y : ℝ) : |x - med c x y| ≤ |x - med c x' y| :=
  abs_sub_clamp_le _ _ _ _

theorem abs_sub_med_le' (c x y y' : ℝ) : |y - med c x y| ≤ |y - med c x y'| := by
  rw [med_comm c x, med_comm c x]
  exact abs_sub_med_le _ _ _ _

theorem min_le_med (c x y : ℝ) : min x y ≤ med c x y :=
  (le_med_iff _ _ _ _).mpr (Or.inl ⟨min_le_left _ _, min_le_right _ _⟩)

theorem med_le_max (c x y : ℝ) : med c x y ≤ max x y := by
  rw [le_max_iff]
  rcases (le_med_iff c x y _).mp le_rfl with h | h | h
  · exact Or.inl h.1
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem med_nonneg {c x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ med c x y :=
  (le_min hx hy).trans (min_le_med c x y)

theorem med_le_one {c x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) : med c x y ≤ 1 :=
  (med_le_max c x y).trans (max_le hx hy)

theorem abs_sub_med_add (c x y : ℝ) : |x - med c x y| + |y - med c x y| = |x - y| := by
  have h := min_le_med c x y
  have h' := med_le_max c x y
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy] at h
    rw [max_eq_right hxy] at h'
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right hxy] at h
    rw [max_eq_left hxy] at h'
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring

/-- The median of `0`, `1` and `c` is `c`, for `c` between them. -/
theorem med_zero_one {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : med c 0 1 = c := by
  rw [med, min_eq_right h1, max_eq_left h1, min_eq_left zero_le_one, max_eq_left h0]

theorem med_one_zero {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : med c 1 0 = c := by
  rw [med_comm, med_zero_one h0 h1]

theorem med_self (c x : ℝ) : med c x x = x :=
  le_antisymm ((med_le_max c x x).trans (max_self x).le) ((min_self x).ge.trans (min_le_med c x x))

theorem med_add_med_le {x x' y y' : ℝ} (hx : x + x' ≤ 1) (hy : y + y' ≤ 1) :
    med (1 / 2) x y + med (1 / 2) x' y' ≤ 1 := by
  rcases (le_med_iff (1 / 2) x y _).mp le_rfl with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rcases (le_med_iff (1 / 2) x' y' _).mp le_rfl with ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ <;>
    linarith

/-- The uniform median of `x`, `y` and `z`: the median of them, `1/3` and `2/3`. -/
def uni (x y z : ℝ) : ℝ :=
  max (max (min (max y z) (1 / 3)) (min (min y z) (2 / 3)))
    (min x (max (max (1 / 3) (min (max y z) (2 / 3))) (min y z)))

theorem le_uni_iff (x y z s : ℝ) :
    s ≤ uni x y z ↔ (s ≤ 1 / 3 ∧ (s ≤ x ∨ s ≤ y ∨ s ≤ z)) ∨
      (s ≤ 2 / 3 ∧ ((s ≤ x ∧ s ≤ y) ∨ (s ≤ x ∧ s ≤ z) ∨ (s ≤ y ∧ s ≤ z))) ∨
      (s ≤ x ∧ s ≤ y ∧ s ≤ z) := by
  have h : s ≤ 1 / 3 → s ≤ 2 / 3 := fun h => by linarith
  simp only [uni, le_max_iff, le_min_iff]
  tauto

theorem uni_swap (x y z : ℝ) : uni x y z = uni y x z := by
  refine eq_of_forall_le_iff fun s => ?_
  rw [le_uni_iff, le_uni_iff]
  tauto

theorem uni_rotate (x y z : ℝ) : uni x y z = uni y z x := by
  refine eq_of_forall_le_iff fun s => ?_
  rw [le_uni_iff, le_uni_iff]
  tauto

theorem abs_sub_uni_le (x x' y z : ℝ) : |x - uni x y z| ≤ |x - uni x' y z| :=
  abs_sub_clamp_le _ _ _ _

theorem abs_sub_uni_le' (x y y' z : ℝ) : |y - uni x y z| ≤ |y - uni x y' z| := by
  rw [uni_rotate x y, uni_rotate x y']
  exact abs_sub_uni_le _ _ _ _

theorem abs_sub_uni_le'' (x y z z' : ℝ) : |z - uni x y z| ≤ |z - uni x y z'| := by
  rw [uni_rotate x y, uni_rotate x y]
  exact abs_sub_uni_le' _ _ _ _

theorem min_le_uni {x y z l : ℝ} (hx : l ≤ x) (hy : l ≤ y) (hz : l ≤ z) : l ≤ uni x y z :=
  (le_uni_iff _ _ _ _).mpr (Or.inr (Or.inr ⟨hx, hy, hz⟩))

theorem uni_le_max {x y z h : ℝ} (hx : x ≤ h) (hy : y ≤ h) (hz : z ≤ h) : uni x y z ≤ h := by
  rcases (le_uni_iff x y z _).mp le_rfl with ⟨_, k | k | k⟩ | ⟨_, k | k | k⟩ | k
  · exact k.trans hx
  · exact k.trans hy
  · exact k.trans hz
  · exact k.1.trans hx
  · exact k.1.trans hx
  · exact k.1.trans hy
  · exact k.1.trans hx

theorem uni_self (x : ℝ) : uni x x x = x :=
  le_antisymm (uni_le_max le_rfl le_rfl le_rfl) (min_le_uni le_rfl le_rfl le_rfl)

theorem uni_add_uni_le {x y z x' y' z' : ℝ} (hx : x + x' ≤ 1) (hy : y + y' ≤ 1)
    (hz : z + z' ≤ 1) : uni x y z + uni x' y' z' ≤ 1 := by
  rcases (le_uni_iff x y z _).mp le_rfl with
      ⟨h, _ | _ | _⟩ | ⟨h, ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;>
    rcases (le_uni_iff x' y' z' _).mp le_rfl with
      ⟨h', _ | _ | _⟩ | ⟨h', ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;>
    linarith

/-- On `0` and `1` the uniform median is the mean. -/
theorem uni_zero_one {x y z : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1) :
    uni x y z = 1 / 3 * (x + y + z) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    norm_num [uni]

end LoopGT.BudgetAggregation.Challenges.EveryNormProportional.Calibration
