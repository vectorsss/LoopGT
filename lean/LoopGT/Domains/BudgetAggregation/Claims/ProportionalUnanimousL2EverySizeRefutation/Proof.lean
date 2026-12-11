module

public import LoopGT.Domains.BudgetAggregation.Claims.ProportionalUnanimousL2EverySizeRefutation
public import LoopGT.Domains.BudgetAggregation.Lemmas.Lp

/-!
# Solution `proportional_unanimous_l2_every_size_refutation`: proof

The conjecture fails for two voters and four projects: with the `ℓ_2` norm, some mechanism is
strategy-proof, unanimous and proportional.

The regular tetrahedron of the divisions of four projects is inscribed in a cube: in the coordinates
`x = q_0 + q_1 - q_2 - q_3`, `y = q_0 - q_1 + q_2 - q_3` and `z = q_0 - q_1 - q_2 + q_3` the unit
divisions are `(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)` and `(-1, -1, 1)`, every other vertex of the
cube `[-1, 1]³`. The squared distance of two divisions is a quarter of the squared distance in these
coordinates. The mechanism selects the coordinate-wise median of the two reports and of the center
`(0, 0, 0)`, the uniform division.

* It is strategy-proof, since the axes are orthogonal, and no voter can move a median of her value,
  another value and `0` closer to her own value (`med_sq_le`).
* It is unanimous, since the median of `a`, `a` and `0` is `a`.
* It is proportional. Two different unit divisions agree in one coordinate and are opposite in the
  other two, so the median is, for example, `(1, 0, 0)` at `(1, 1, 1)` and `(1, -1, -1)`: their
  midpoint.
* The median is in the tetrahedron (`med_sum`): each face is `a + b + c ≥ -1` for `(a, b, c)` the
  coordinates up to signs, and in each coordinate either the median is at least both reports, or it
  is at least `0` and at least one of them.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.ProportionalUnanimousL2EverySizeRefutation

open Environment

/-! ## The median with `0` -/

/-- The median of `a`, `b` and `0`. -/
def med (a b : ℝ) : ℝ :=
  max (min a b) (min 0 (max a b))

theorem med_comm (a b : ℝ) : med a b = med b a := by
  simp only [med, min_comm a b, max_comm a b]

theorem med_self (a : ℝ) : med a a = a := by
  simp [med]

theorem med_neg (a b : ℝ) : med (-a) (-b) = -med a b := by
  simp only [med, min_def, max_def]
  split_ifs <;> linarith

/-- The median is at least both values, or it is at least `0` and at least one of them. -/
theorem med_cases (a b : ℝ) :
    (a ≤ med a b ∧ b ≤ med a b) ∨ 0 ≤ med a b ∧ (a ≤ med a b ∨ b ≤ med a b) := by
  have h1 : min a b ≤ med a b := le_max_left _ _
  have h2 : min 0 (max a b) ≤ med a b := le_max_right _ _
  rcases le_total 0 (max a b) with h | h
  · rw [min_eq_left h] at h2
    exact Or.inr ⟨h2, (min_le_iff.mp h1)⟩
  · rw [min_eq_right h] at h2
    exact Or.inl ⟨(le_max_left _ _).trans h2, (le_max_right _ _).trans h2⟩

theorem min_le_med (a b : ℝ) : min b 0 ≤ med a b := by
  simp only [med, min_def, max_def]
  split_ifs <;> linarith

/-- The median is at most `a`, or it is the smaller one of `b` and `0`. -/
theorem med_le (a b : ℝ) : med a b ≤ a ∨ med a b ≤ min b 0 := by
  rcases le_total a b with h1 | h1 <;> rcases le_total a 0 with h2 | h2 <;>
    rcases le_total b 0 with h3 | h3 <;> simp only [med, min_def, max_def] <;> split_ifs <;>
    first
      | (left; linarith)
      | (right; linarith)

/-- If the voter with the value `a` finds the median above it, then no report moves it down. -/
theorem med_le_med (a b r : ℝ) (h : a < med a b) : med a b ≤ med r b :=
  ((med_le a b).resolve_left (not_le.mpr h)).trans (min_le_med r b)

/-- A voter with the value `a` moves the median no closer to `a` by another report. -/
theorem med_sq_le (a b r : ℝ) : (a - med a b) ^ 2 ≤ (a - med r b) ^ 2 := by
  rw [sq_le_sq]
  rcases lt_trichotomy a (med a b) with h | h | h
  · have h' := med_le_med a b r h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [← h, sub_self, abs_zero]
    exact abs_nonneg _
  · have h' := med_le_med (-a) (-b) (-r) (by rw [med_neg]; linarith)
    rw [med_neg, med_neg] at h'
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- If two points are in the half-space `x + y + z ≥ -1`, the first one in the cube, then their
median with `0` is in the half-space too. -/
theorem med_sum {a b : Fin 3 → ℝ} (ha : ∀ k, -1 ≤ a k)
    (hsa : -1 ≤ a 0 + a 1 + a 2) (hsb : -1 ≤ b 0 + b 1 + b 2) :
    -1 ≤ med (a 0) (b 0) + med (a 1) (b 1) + med (a 2) (b 2) := by
  have a0 := ha 0
  have a1 := ha 1
  have a2 := ha 2
  rcases med_cases (a 0) (b 0) with ⟨h0, h0'⟩ | ⟨h0, h0' | h0'⟩ <;>
    rcases med_cases (a 1) (b 1) with ⟨h1, h1'⟩ | ⟨h1, h1' | h1'⟩ <;>
    rcases med_cases (a 2) (b 2) with ⟨h2, h2'⟩ | ⟨h2, h2' | h2'⟩ <;>
    linarith

/-! ## The coordinates -/

/-- The coordinate `q_0 + q_1 - q_2 - q_3`. -/
def cx (q : Division 4) : ℝ := q.share 0 + q.share 1 - q.share 2 - q.share 3

/-- The coordinate `q_0 - q_1 + q_2 - q_3`. -/
def cy (q : Division 4) : ℝ := q.share 0 - q.share 1 + q.share 2 - q.share 3

/-- The coordinate `q_0 - q_1 - q_2 + q_3`. -/
def cz (q : Division 4) : ℝ := q.share 0 - q.share 1 - q.share 2 + q.share 3

theorem sum_shares (q : Division 4) : q.share 0 + q.share 1 + q.share 2 + q.share 3 = 1 := by
  rw [← Fin.sum_univ_four]
  exact q.sum_share

/-- The median of two points of the tetrahedron and of its center is in each half-space that the
signs `s` and `t` give. -/
theorem face (p q : Division 4) (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    0 ≤ 1 + s * med (cx p) (cx q) + t * med (cy p) (cy q) + s * t * med (cz p) (cz q) := by
  have hp := sum_shares p
  have hq := sum_shares q
  have p0 := p.share_nonneg 0
  have p1 := p.share_nonneg 1
  have p2 := p.share_nonneg 2
  have p3 := p.share_nonneg 3
  have q0 := q.share_nonneg 0
  have q1 := q.share_nonneg 1
  have q2 := q.share_nonneg 2
  have q3 := q.share_nonneg 3
  have hsign : ∀ u : ℝ, u = 1 ∨ u = -1 → ∀ a b, med (u * a) (u * b) = u * med a b := by
    rintro u (rfl | rfl) a b
    · simp
    · simpa using med_neg a b
  have hst : s * t = 1 ∨ s * t = -1 := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
  have key : ∀ r : Division 4, r = p ∨ r = q →
      (∀ k, -1 ≤ (![s * cx r, t * cy r, s * t * cz r] : Fin 3 → ℝ) k) ∧
        -1 ≤ s * cx r + t * cy r + s * t * cz r := by
    rintro r (rfl | rfl) <;> refine ⟨fun k => ?_, ?_⟩ <;>
      [fin_cases k; skip; fin_cases k; skip] <;>
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      simp [cx, cy, cz] <;> linarith
  have h := med_sum (a := ![s * cx p, t * cy p, s * t * cz p])
    (b := ![s * cx q, t * cy q, s * t * cz q]) (key p (Or.inl rfl)).1 (key p (Or.inl rfl)).2
    (key q (Or.inr rfl)).2
  simp only [Matrix.cons_val] at h
  rw [hsign s hs, hsign t ht, hsign _ hst] at h
  linarith

/-- The mechanism: the median of the two reports and of the uniform division, in the three
coordinates. -/
def rule (p q : Division 4) : Division 4 where
  share := ![(1 + med (cx p) (cx q) + med (cy p) (cy q) + med (cz p) (cz q)) / 4,
    (1 + med (cx p) (cx q) - med (cy p) (cy q) - med (cz p) (cz q)) / 4,
    (1 - med (cx p) (cx q) + med (cy p) (cy q) - med (cz p) (cz q)) / 4,
    (1 - med (cx p) (cx q) - med (cy p) (cy q) + med (cz p) (cz q)) / 4]
  share_nonneg j := by
    have h0 := face p q 1 1 (by simp) (by simp)
    have h1 := face p q 1 (-1) (by simp) (by simp)
    have h2 := face p q (-1) 1 (by simp) (by simp)
    have h3 := face p q (-1) (-1) (by simp) (by simp)
    fin_cases j <;> simp <;> linarith
  sum_share := by
    simp [Fin.sum_univ_four]
    ring

theorem cx_rule (p q : Division 4) : cx (rule p q) = med (cx p) (cx q) := by
  simp [cx, rule]
  ring

theorem cy_rule (p q : Division 4) : cy (rule p q) = med (cy p) (cy q) := by
  simp [cy, rule]
  ring

theorem cz_rule (p q : Division 4) : cz (rule p q) = med (cz p) (cz q) := by
  simp [cz, rule]
  ring

theorem rule_comm (p q : Division 4) : rule p q = rule q p := by
  ext j
  simp only [rule, med_comm (cx p), med_comm (cy p), med_comm (cz p)]

theorem rule_self (p : Division 4) : rule p p = p := by
  have h := sum_shares p
  ext j
  fin_cases j <;> simp [rule, med_self, cx, cy, cz] <;> linarith

/-! ## The squared distance -/

/-- The squared `ℓ_2` distance of two divisions of four projects. -/
def sqd (p q : Division 4) : ℝ :=
  (p.share 0 - q.share 0) ^ 2 + (p.share 1 - q.share 1) ^ 2 + (p.share 2 - q.share 2) ^ 2 +
    (p.share 3 - q.share 3) ^ 2

theorem sqd_eq (p q : Division 4) :
    sqd p q = 1 / 4 * ((cx p - cx q) ^ 2 + (cy p - cy q) ^ 2 + (cz p - cz q) ^ 2) := by
  have hp : p.share 3 = 1 - p.share 0 - p.share 1 - p.share 2 := by linarith [sum_shares p]
  have hq : q.share 3 = 1 - q.share 0 - q.share 1 - q.share 2 := by linarith [sum_shares q]
  simp only [sqd, cx, cy, cz, hp, hq]
  ring

theorem sqd_rule_le (p q r : Division 4) : sqd p (rule p q) ≤ sqd p (rule r q) := by
  simp only [sqd_eq, cx_rule, cy_rule, cz_rule]
  linarith [med_sq_le (cx p) (cx q) (cx r), med_sq_le (cy p) (cy q) (cy r),
    med_sq_le (cz p) (cz q) (cz r)]

theorem rule_unit (i j k : Fin 4) : (rule (unitDivision i) (unitDivision j)).share k =
    1 / 2 * ((unitDivision i).share k + (unitDivision j).share k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [rule, med, cx, cy, cz, unitDivision] <;> norm_num

/-! ## The challenge -/

/-- The environment with two voters, four projects and the `ℓ_2` norm. -/
abbrev env : Environment := lpEnvironment 2 4 2 (by norm_num)

theorem disutility_le {p q q' : Division 4} (h : sqd p q ≤ sqd p q') :
    env.disutility p q ≤ env.disutility p q' := by
  have key : ∀ p q : Division 4, env.disutility p q = Real.sqrt (sqd p q) := by
    intro p q
    refine (lpNorm_apply (m := 4) (p := 2) (by norm_num) (p.diff q)).trans ?_
    rw [Real.sqrt_eq_rpow, Fin.sum_univ_four]
    simp only [Real.rpow_two, sq_abs]
    rfl
  rw [key, key]
  exact Real.sqrt_le_sqrt h

theorem solution : Stmt_solution := by
  rintro ⟨-, h⟩
  refine h env (lpEnvironment_valid two_pos four_pos (by norm_num))
    ⟨lpEnvironment_isLp 2 4 (by norm_num), show 3 ≤ 4 by norm_num, le_refl 2⟩
    (fun P : Fin 2 → Division 4 => rule (P 0) (P 1)) ⟨?_, ?_, ?_⟩
  · intro P i r
    change Fin 2 → Division 4 at P
    change Fin 2 at i
    change Division 4 at r
    apply disutility_le
    fin_cases i
    · exact sqd_rule_le (P 0) (P 1) r
    · change sqd (P 1) (rule (P 0) (P 1)) ≤ sqd (P 1) (rule (P 0) r)
      rw [rule_comm (P 0), rule_comm (P 0)]
      exact sqd_rule_le (P 1) (P 0) r
  · intro p
    exact rule_self p
  · intro P hP k
    change Fin 2 → Division 4 at P
    obtain ⟨i, hi⟩ := hP (0 : Fin 2)
    obtain ⟨j, hj⟩ := hP (1 : Fin 2)
    change P 0 = unitDivision i at hi
    change P 1 = unitDivision j at hj
    change (rule (P 0) (P 1)).share k = 1 / ((2 : ℕ) : ℝ) * ∑ v : Fin 2, (P v).share k
    rw [Fin.sum_univ_two, hi, hj]
    refine (rule_unit i j k).trans ?_
    norm_num
    rfl

end LoopGT.BudgetAggregation.ProportionalUnanimousL2EverySizeRefutation
