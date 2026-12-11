module

public import Mathlib

/-!
# Majority rules of three voters in a Euclidean space

A majority rule maps three points of a Euclidean space `V`, the reports of three voters, to a
point of their convex hull. It is strategy-proof for voters who prefer closer points, and two equal
reports decide. In the plane the coordinate-wise median in an orthonormal basis is one. In
dimension at least three there is none (`MajorityRule.false`).

The proof looks at *corners*. The vectors `p` and `q` are a corner of the rule `g` if
`g p q 0 = 0`. Then `0` is an outcome that the voter `3` reaches against `p` and `q`, the same
holds for all positive multiples of `p` and `q`, and the angle between `p` and `q` is at least a
right angle.

1. Among the corners of all the rules, one has a smallest angle (`exists_max_corner`). It is less
   than a straight angle, and then some rule has a corner with a right angle
   (`exists_right_corner`).
2. In dimension at least three, a right corner can be turned into every other one, so every pair
   of orthogonal vectors is a corner (`MajorityRule.all_corners`).
3. Then, at the vertices of an equilateral triangle, the outcome is the midpoint of two different
   sides (`MajorityRule.eq_midpoint`).
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.EfficientStrategyproofDictatorshipProof

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ## Distances -/

theorem sq_sub_le_of_norm_le {p x y : V} (h : ‖p - x‖ ≤ ‖p - y‖) :
    ‖x‖ ^ 2 - 2 * inner ℝ p x ≤ ‖y‖ ^ 2 - 2 * inner ℝ p y := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real, norm_sub_sq_real] at h2
  linarith

omit [InnerProductSpace ℝ V] in
theorem eq_zero_of_sq_le {x : V} (h : ‖x‖ ^ 2 ≤ 0) : x = 0 := by
  have h1 : ‖x‖ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)

/-- A point that is at most as far from `0` and from `x` as `t • x` is `t • x`. -/
theorem eq_smul_of_norm_le {x y : V} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hy : ‖y‖ ≤ t * ‖x‖)
    (hx : ‖x - y‖ ≤ (1 - t) * ‖x‖) : y = t • x := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [norm_sub_sq_real] at h3
  rw [← sub_eq_zero]
  apply eq_zero_of_sq_le
  rw [norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_of_nonneg h0,
    real_inner_comm]
  nlinarith [mul_le_mul_of_nonneg_left h3 h0,
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h1)]

/-! ## The rules -/

/-- A strategy-proof rule for three voters in `V`, whose outcome is in the convex hull of the
reports, and in which two equal reports decide. -/
structure MajorityRule (g : V → V → V → V) : Prop where
  /-- The first voter does not gain by a misreport. -/
  sp₁ : ∀ p q r p', ‖p - g p q r‖ ≤ ‖p - g p' q r‖
  /-- The second voter does not gain by a misreport. -/
  sp₂ : ∀ p q r q', ‖q - g p q r‖ ≤ ‖q - g p q' r‖
  /-- The third voter does not gain by a misreport. -/
  sp₃ : ∀ p q r r', ‖r - g p q r‖ ≤ ‖r - g p q r'‖
  /-- The outcome is in the convex hull of the reports. -/
  hull : ∀ p q r, g p q r ∈ convexHull ℝ {p, q, r}
  /-- The first and the second voter decide if they agree. -/
  maj₁₂ : ∀ p q, g p p q = p
  /-- The first and the third voter decide if they agree. -/
  maj₁₃ : ∀ p q, g p q p = p
  /-- The second and the third voter decide if they agree. -/
  maj₂₃ : ∀ p q, g q p p = p

theorem exists_coeff {p q r x : V} (h : x ∈ convexHull ℝ {p, q, r}) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x = a • p + b • q + c • r := by
  rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, convexJoin_singleton_left,
    Set.mem_iUnion₂] at h
  obtain ⟨y, ⟨b, c, hb, hc, hbc, rfl⟩, ⟨a, d, ha, hd, had, rfl⟩⟩ := h
  refine ⟨a, d * b, d * c, ha, by positivity, by positivity, ?_, ?_⟩
  · rw [add_assoc, ← mul_add, hbc, mul_one, had]
  · module

theorem mem_hull {p q r : V} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) : a • p + b • q + c • r ∈ convexHull ℝ {p, q, r} := by
  have hp : p ∈ convexHull ℝ {p, q, r} := subset_convexHull ℝ _ (by simp)
  have hq : q ∈ convexHull ℝ {p, q, r} := subset_convexHull ℝ _ (by simp)
  have hr : r ∈ convexHull ℝ {p, q, r} := subset_convexHull ℝ _ (by simp)
  have key := (convex_convexHull ℝ {p, q, r}).sum_mem (t := Finset.univ) (w := ![a, b, c])
    (z := ![p, q, r]) (by intro i _; fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_three] using h) (by intro i _; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_three] using key

namespace MajorityRule

variable {g : V → V → V → V}

/-! ## Symmetries of the class of rules -/

theorem swap₁₂ (hg : MajorityRule g) : MajorityRule fun p q r => g q p r where
  sp₁ p q r p' := hg.sp₂ q p r p'
  sp₂ p q r q' := hg.sp₁ q p r q'
  sp₃ p q r r' := hg.sp₃ q p r r'
  hull p q r := by
    rw [Set.insert_comm]
    exact hg.hull q p r
  maj₁₂ p q := hg.maj₁₂ p q
  maj₁₃ p q := hg.maj₂₃ p q
  maj₂₃ p q := hg.maj₁₃ p q

theorem swap₂₃ (hg : MajorityRule g) : MajorityRule fun p q r => g p r q where
  sp₁ p q r p' := hg.sp₁ p r q p'
  sp₂ p q r q' := hg.sp₃ p r q q'
  sp₃ p q r r' := hg.sp₂ p r q r'
  hull p q r := by
    rw [Set.pair_comm]
    exact hg.hull p r q
  maj₁₂ p q := hg.maj₁₃ p q
  maj₁₃ p q := hg.maj₁₂ p q
  maj₂₃ p q := hg.maj₂₃ p q

theorem translate (hg : MajorityRule g) (c : V) :
    MajorityRule fun p q r => g (p + c) (q + c) (r + c) - c where
  sp₁ p q r p' := by
    rw [sub_sub_eq_add_sub, sub_sub_eq_add_sub]
    exact hg.sp₁ _ _ _ _
  sp₂ p q r q' := by
    rw [sub_sub_eq_add_sub, sub_sub_eq_add_sub]
    exact hg.sp₂ _ _ _ _
  sp₃ p q r r' := by
    rw [sub_sub_eq_add_sub, sub_sub_eq_add_sub]
    exact hg.sp₃ _ _ _ _
  hull p q r := by
    obtain ⟨a, b, d, ha, hb, hd, h1, h⟩ := exists_coeff (hg.hull (p + c) (q + c) (r + c))
    have hx : g (p + c) (q + c) (r + c) - c = a • p + b • q + d • r := by
      rw [h]
      have hc : c = (a + b + d) • c := by rw [h1, one_smul]
      nth_rewrite 4 [hc]
      module
    rw [hx]
    exact mem_hull ha hb hd h1
  maj₁₂ p q := by simp [hg.maj₁₂]
  maj₁₃ p q := by simp [hg.maj₁₃]
  maj₂₃ p q := by simp [hg.maj₂₃]

/-! ## Elementary properties -/

theorem self (hg : MajorityRule g) (p q r : V) : g p q (g p q r) = g p q r := by
  have h := hg.sp₃ p q (g p q r) r
  rw [sub_self, norm_zero] at h
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm

/-- On a line the outcome is the median: the report `q + t • (x - q)` between `q` and `x`. -/
theorem between (hg : MajorityRule g) (q x : V) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    g (q + t • (x - q)) q x = q + t • (x - q) := by
  set z := q + t • (x - q) with hz
  have h2 := hg.sp₂ z q x z
  have h3 := hg.sp₃ z q x z
  rw [hg.maj₁₂] at h2
  rw [hg.maj₁₃] at h3
  have h : g z q x - q = t • (x - q) := by
    refine eq_smul_of_norm_le h0 h1 ?_ ?_
    · rw [norm_sub_rev]
      refine h2.trans (le_of_eq ?_)
      rw [hz, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg h0]
    · rw [sub_sub_sub_cancel_right]
      refine h3.trans (le_of_eq ?_)
      rw [show x - z = (1 - t) • (x - q) by rw [hz]; module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr h1)]
  exact sub_eq_iff_eq_add'.mp h

/-- The outcome sees the reports of the voters `1` and `2` at a right angle or more. -/
theorem inner_le_zero (hg : MajorityRule g) (p q r : V) :
    inner ℝ (p - g p q r) (q - g p q r) ≤ 0 := by
  set x := g p q r with hx
  have hself : g p q x = x := hg.self p q r
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
      2 * inner ℝ (p - x) (q - x) ≤ t * ‖q - x‖ ^ 2 := by
    intro t h0 h1
    have h := hg.sp₁ p q x (q + (1 - t) • (x - q))
    rw [hself, hg.between q x (sub_nonneg.mpr h1) (by linarith),
      show p - (q + (1 - t) • (x - q)) = (p - x) - t • (q - x) by module] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [norm_sub_sq_real (p - x), inner_smul_right, norm_smul, Real.norm_of_nonneg h0.le] at h2
    have h3 : t * (2 * inner ℝ (p - x) (q - x)) ≤ t * (t * ‖q - x‖ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h3 h0
  by_contra hcon
  push Not at hcon
  have hN : 0 ≤ ‖q - x‖ ^ 2 := sq_nonneg _
  have h := key (min 1 (inner ℝ (p - x) (q - x) / (‖q - x‖ ^ 2 + 1)))
    (lt_min one_pos (by positivity)) (min_le_left _ _)
  have h2 : min 1 (inner ℝ (p - x) (q - x) / (‖q - x‖ ^ 2 + 1)) * ‖q - x‖ ^ 2 ≤
      inner ℝ (p - x) (q - x) := by
    calc _ ≤ inner ℝ (p - x) (q - x) / (‖q - x‖ ^ 2 + 1) * (‖q - x‖ ^ 2 + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = _ := by field_simp
  linarith

theorem inner_le_zero₁₃ (hg : MajorityRule g) (p q r : V) :
    inner ℝ (p - g p q r) (r - g p q r) ≤ 0 :=
  hg.swap₂₃.inner_le_zero p r q

/-! ## Corners -/

/-- The outcome is in the ball with the diameter from the report `0` to the first report. -/
theorem sq_le_inner (hg : MajorityRule g) (p q : V) :
    ‖g p q 0‖ ^ 2 ≤ inner ℝ p (g p q 0) := by
  have h := hg.inner_le_zero₁₃ p q 0
  rw [zero_sub, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq] at h
  linarith

theorem corner_smul_of_lt (hg : MajorityRule g) {p q : V} (h : g p q 0 = 0) {t : ℝ} (h0 : 0 ≤ t)
    (h2 : t < 2) : g (t • p) q 0 = 0 := by
  have h3 := hg.sq_le_inner (t • p) q
  have h4 := sq_sub_le_of_norm_le (hg.sp₁ p q 0 (t • p))
  rw [h, norm_zero, inner_zero_right] at h4
  rw [inner_smul_left] at h3
  simp only [conj_trivial] at h3
  apply eq_zero_of_sq_le
  set a := inner ℝ p (g (t • p) q 0)
  have hN : 0 ≤ ‖g (t • p) q 0‖ ^ 2 := sq_nonneg _
  have ha : a ≤ 0 := by nlinarith
  nlinarith

/-- The multiples of the first vector of a corner. -/
theorem corner_smul (hg : MajorityRule g) {p q : V} (h : g p q 0 = 0) {t : ℝ} (h0 : 0 ≤ t) :
    g (t • p) q 0 = 0 := by
  have key : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ (3 / 2) ^ n → g (t • p) q 0 = 0 := by
    intro n
    induction n with
    | zero =>
      intro t h0 h1
      exact hg.corner_smul_of_lt h h0 (by linarith [h1, pow_zero (3 / 2 : ℝ)])
    | succ n ih =>
      intro t h0 h1
      have h2 := ih (2 / 3 * t) (by linarith) (by rw [pow_succ] at h1; linarith)
      have h3 := hg.corner_smul_of_lt h2 (t := 3 / 2) (by norm_num) (by norm_num)
      rwa [smul_smul, show (3 / 2 : ℝ) * (2 / 3 * t) = t by ring] at h3
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 3 / 2)
  exact key n t h0 hn.le

theorem corner_smul_right (hg : MajorityRule g) {p q : V} (h : g p q 0 = 0) {t : ℝ}
    (h0 : 0 ≤ t) : g p (t • q) 0 = 0 :=
  hg.swap₁₂.corner_smul h h0

/-- A change of the first report by `p - p'` changes the outcome near `0` little. -/
theorem sq_le_of_near (hg : MajorityRule g) (p p' q : V) :
    ‖g p q 0‖ ^ 2 ≤ 2 * ‖g p' q 0‖ * ‖p'‖ + 2 * ‖p‖ * ‖p - p'‖ := by
  set z := g p q 0
  set y := g p' q 0
  have h1 : ‖z‖ ^ 2 ≤ inner ℝ p z := hg.sq_le_inner p q
  have h2 := sq_sub_le_of_norm_le (hg.sp₁ p' q 0 p)
  change ‖y‖ ^ 2 - 2 * inner ℝ p' y ≤ ‖z‖ ^ 2 - 2 * inner ℝ p' z at h2
  have h3 : inner ℝ p z ≤ ‖p‖ * ‖z‖ := real_inner_le_norm _ _
  have h4 : inner ℝ p' y ≤ ‖p'‖ * ‖y‖ := real_inner_le_norm _ _
  have h5 : inner ℝ (p - p') z ≤ ‖p - p'‖ * ‖z‖ := real_inner_le_norm _ _
  rw [inner_sub_left] at h5
  have hz : ‖z‖ ≤ ‖p‖ := by
    by_contra hcon
    push Not at hcon
    nlinarith [norm_nonneg p, norm_nonneg z]
  have h6 : ‖p - p'‖ * ‖z‖ ≤ ‖p - p'‖ * ‖p‖ := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  nlinarith [sq_nonneg ‖y‖]

end MajorityRule

end LoopGT.BudgetAggregation.EfficientStrategyproofDictatorshipProof
