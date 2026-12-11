module

public import LoopGT.Domains.BudgetAggregation.Claims.ProportionalUnanimousL2Refutation
public import LoopGT.Domains.BudgetAggregation.Lemmas.Lp

/-!
# Solution `proportional_unanimous_l2_refutation`: proof

The conjecture fails for two voters and three projects: with the `ℓ_2` norm, no mechanism is
strategy-proof, unanimous and proportional.

Let `F p q` be the outcome at the reports `p` and `q`, and call the outcomes `F p q`, for all `p`,
the options of the first voter at `q`. By strategy-proofness `F p q` is the option at `q` nearest
to `p`, and the same holds with the voters exchanged.

* `Rule.inner_le`: the angle at the outcome `x = F p q` between `p` and `q` is not acute. For the
  outcome stays `x` if the second voter reports a division `r` on the segment from `q` to `x`
  instead, and by unanimity the first voter could then get `r`.
* `Rule.star`: the options at `q` are star-shaped around `q`. For on the segment from an option `z`
  to `q`, the distance to the nearest option does not grow, by `Rule.inner_le`, and it is `0`
  at `z`.
* `Rule.normal`: so if `p` is the outcome of the first voter with the report `p` and the second
  with `s`, then `F p q` is, for every `q`, in the half-space through `p` that points away from `s`.

Let `a`, `b`, `c` be the unit divisions and `m = (a + b) / 2`, `m' = (a + c) / 2`,
`g = (a + b + c) / 3`. By proportionality `F m a = F m b = m`, so `F m q` is always on the line
through `m` and `c`, and `F p m'` on the line through `m'` and `b`. Hence `F m m' = g`. Now let
`p = (2 a + b) / 3` and `q = (2 a + c) / 3`. Then `F m q = g`, so `(q + g) / 2` is an option of the
first voter at `q`, and `F p m' = g`, so `(p + g) / 2` is one of the second voter at `p`. And
`F p a = p`. These facts bound the distances from `p`, `q`, `m`, `m'` and `a` to the division
`F p q`, and no division satisfies all five bounds.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.ProportionalUnanimousL2Refutation

open Environment

/-! ## The squared distance -/

/-- The squared `ℓ_2` distance of two divisions of three projects. -/
def sqd (p q : Division 3) : ℝ :=
  (p.share 0 - q.share 0) ^ 2 + (p.share 1 - q.share 1) ^ 2 + (p.share 2 - q.share 2) ^ 2

theorem sum_shares (p : Division 3) : p.share 0 + p.share 1 + p.share 2 = 1 := by
  rw [← Fin.sum_univ_three]
  exact p.sum_share

theorem ext_shares {p q : Division 3} (h0 : p.share 0 = q.share 0) (h1 : p.share 1 = q.share 1)
    (h2 : p.share 2 = q.share 2) : p = q := by
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

theorem eq_of_sqd_le_zero {p q : Division 3} (h : sqd p q ≤ 0) : p = q := by
  unfold sqd at h
  have h0 := sq_nonneg (p.share 0 - q.share 0)
  have h1 := sq_nonneg (p.share 1 - q.share 1)
  have h2 := sq_nonneg (p.share 2 - q.share 2)
  exact ext_shares (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith)))
    (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith)))
    (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith)))

/-- The inner product of `p - x` and `q - x`. -/
def inner3 (x p q : Division 3) : ℝ :=
  (p.share 0 - x.share 0) * (q.share 0 - x.share 0) +
    (p.share 1 - x.share 1) * (q.share 1 - x.share 1) +
      (p.share 2 - x.share 2) * (q.share 2 - x.share 2)

theorem sqd_self (p : Division 3) : sqd p p = 0 := by
  simp [sqd]

theorem sqd_nonneg (p q : Division 3) : 0 ≤ sqd p q := by
  unfold sqd
  positivity

/-- The squared distance to the division `(1 - t) x + t q`. -/
theorem sqd_mix (p x q : Division 3) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    sqd p (x.mix q t h0 h1) = sqd p x - 2 * t * inner3 x p q + t ^ 2 * sqd x q := by
  simp only [sqd, inner3, Division.mix]
  ring

/-- If `2 t a ≤ t² b` for all small `t > 0`, then `a ≤ 0`. -/
theorem nonpos_of_small {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t < 1 → 2 * t * a ≤ t ^ 2 * b) : a ≤ 0 := by
  by_contra ha
  push Not at ha
  have hd : 0 < a + b + 1 := by linarith
  have ht0 : 0 < a / (a + b + 1) := div_pos ha hd
  have ht1 : a / (a + b + 1) < 1 := (div_lt_one hd).mpr (by linarith)
  have h1 := h _ ht0 ht1
  have h2 : a / (a + b + 1) * (a + b + 1) = a := div_mul_cancel₀ _ hd.ne'
  set t := a / (a + b + 1)
  have h3 : 2 * a ≤ t * b := by
    have : t * (2 * a) ≤ t * (t * b) := by linarith
    exact le_of_mul_le_mul_left this ht0
  nlinarith

/-! ## Strategy-proof and unanimous rules for two voters -/

/-- A strategy-proof and unanimous rule for two voters and three projects. -/
structure Rule (F : Division 3 → Division 3 → Division 3) : Prop where
  /-- The first voter does not gain by a misreport. -/
  left : ∀ p q r, sqd p (F p q) ≤ sqd p (F r q)
  /-- The second voter does not gain by a misreport. -/
  right : ∀ p q r, sqd q (F p q) ≤ sqd q (F p r)
  /-- The rule is unanimous. -/
  unanimous : ∀ p, F p p = p

namespace Rule

variable {F : Division 3 → Division 3 → Division 3}

theorem swap (hF : Rule F) : Rule fun p q => F q p :=
  ⟨fun p q r => hF.right q p r, fun p q r => hF.left q p r, hF.unanimous⟩

/-- An option of the first voter at `q` is the outcome if she reports it. -/
theorem idem (hF : Rule F) (p q : Division 3) : F (F p q) q = F p q := by
  have h := hF.left (F p q) q p
  rw [sqd_self] at h
  exact (eq_of_sqd_le_zero h).symm

theorem idem' (hF : Rule F) (p q : Division 3) : F p (F p q) = F p q :=
  hF.swap.idem q p

/-- The outcome `x` stays if the second voter moves her report towards it. -/
theorem stay (hF : Rule F) {p q x : Division 3} (hx : F p q = x) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) : F p (x.mix q t h0.le h1.le) = x := by
  have h2 := hF.right p (x.mix q t h0.le h1.le) q
  have h3 := hF.right p q (x.mix q t h0.le h1.le)
  rw [hx] at h2 h3
  generalize F p (x.mix q t h0.le h1.le) = w at h2 h3
  have e1 : sqd q w = sqd q x - 2 * inner3 x q w + sqd x w := by
    simp only [sqd, inner3]
    ring
  have e2 : sqd (x.mix q t h0.le h1.le) w =
      sqd (x.mix q t h0.le h1.le) x - 2 * t * inner3 x q w + sqd x w := by
    simp only [sqd, inner3, Division.mix]
    ring
  have h4 : t * (2 * inner3 x q w) ≤ t * sqd x w :=
    mul_le_mul_of_nonneg_left (by linarith) h0.le
  have h5 : (1 - t) * sqd x w ≤ 0 := by linarith
  have h6 : sqd x w ≤ 0 := by
    by_contra h
    push Not at h
    have := mul_pos (sub_pos.mpr h1) h
    linarith
  exact (eq_of_sqd_le_zero h6).symm

/-- The angle at the outcome between the two reports is not acute. -/
theorem inner_le (hF : Rule F) {p q x : Division 3} (hx : F p q = x) : inner3 x p q ≤ 0 := by
  refine nonpos_of_small (sqd_nonneg x q) fun t h0 h1 => ?_
  have h := hF.left p (x.mix q t h0.le h1.le) (x.mix q t h0.le h1.le)
  rw [hF.stay hx h0 h1, hF.unanimous, sqd_mix] at h
  linarith

/-- The options of the first voter at `q` are star-shaped around `q`. -/
theorem star (hF : Rule F) {p q z : Division 3} (hz : F p q = z) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : F (z.mix q t h0 h1) q = z.mix q t h0 h1 := by
  have hzz : F z q = z := by
    rw [← hz]
    exact hF.idem p q
  -- The distance to the nearest option after `k` steps of length `s`.
  have key : ∀ (s : ℝ) (_ : 0 ≤ s) (k : ℕ) (hk0 : 0 ≤ k * s) (hk1 : k * s ≤ 1),
      sqd (z.mix q (k * s) hk0 hk1) (F (z.mix q (k * s) hk0 hk1) q) ≤ k * (s ^ 2 * sqd z q) := by
    intro s hs k
    induction k with
    | zero =>
      intro hk0 hk1
      have e : z.mix q ((0 : ℕ) * s) hk0 hk1 = z := by
        apply Division.ext
        ext j
        simp [Division.mix]
      rw [e, hzz, sqd_self]
      simp
    | succ k ih =>
      intro hk0 hk1
      push_cast at hk0 hk1
      have hk0' : 0 ≤ (k : ℝ) * s := by positivity
      have hk1' : (k : ℝ) * s ≤ 1 := by linarith
      have h2 := ih hk0' hk1'
      generalize hx : F (z.mix q (k * s) hk0' hk1') q = x at h2
      have h3 := hF.inner_le hx
      have h4 := hF.left (z.mix q ((k + 1 : ℕ) * s) (by push_cast; exact hk0)
        (by push_cast; exact hk1)) q (z.mix q (k * s) hk0' hk1')
      rw [hx] at h4
      refine h4.trans ?_
      -- The inner product of `r - x` and `q - z`, for the division `r` after `k` steps.
      set c : ℝ := ((z.mix q (k * s) hk0' hk1').share 0 - x.share 0) * (q.share 0 - z.share 0) +
        ((z.mix q (k * s) hk0' hk1').share 1 - x.share 1) * (q.share 1 - z.share 1) +
          ((z.mix q (k * s) hk0' hk1').share 2 - x.share 2) * (q.share 2 - z.share 2) with hc
      have e1 : inner3 x (z.mix q (k * s) hk0' hk1') q =
          (1 - k * s) * c + sqd (z.mix q (k * s) hk0' hk1') x := by
        rw [hc]
        simp only [inner3, sqd, Division.mix]
        ring
      have e2 : sqd (z.mix q ((k + 1 : ℕ) * s) (by push_cast; exact hk0)
          (by push_cast; exact hk1)) x =
            sqd (z.mix q (k * s) hk0' hk1') x + 2 * s * c + s ^ 2 * sqd z q := by
        rw [hc]
        simp only [sqd, Division.mix]
        push_cast
        ring
      have h5 : s * c ≤ 0 := by
        rcases hs.eq_or_lt with rfl | hs'
        · simp
        · have h6 : 0 < 1 - (k : ℝ) * s := by linarith
          have h7 : (1 - (k : ℝ) * s) * c ≤ 0 := by
            linarith [sqd_nonneg (z.mix q (k * s) hk0' hk1') x]
          have h8 : c ≤ 0 := by
            by_contra h
            push Not at h
            have := mul_pos h6 h
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos hs h8
      rw [e2]
      push_cast
      linarith
  -- `N` steps of length `t / N`.
  have hN : ∀ N : ℕ, 0 < N →
      N * sqd (z.mix q t h0 h1) (F (z.mix q t h0 h1) q) ≤ t ^ 2 * sqd z q := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have e : (N : ℝ) * (t / N) = t := by field_simp
    have h := key (t / N) (by positivity) N (by rw [e]; exact h0) (by rw [e]; exact h1)
    simp only [e] at h
    have h2 := mul_le_mul_of_nonneg_left h hN'.le
    refine h2.trans (le_of_eq ?_)
    field_simp
  refine (eq_of_sqd_le_zero ?_).symm
  by_contra hpos
  push Not at hpos
  obtain ⟨N, hN'⟩ := exists_nat_gt (t ^ 2 * sqd z q / sqd (z.mix q t h0 h1)
    (F (z.mix q t h0 h1) q))
  have hN0 : 0 < N + 1 := N.succ_pos
  have h := hN (N + 1) hN0
  rw [div_lt_iff₀ hpos] at hN'
  push_cast at h
  linarith

/-- If `p` is the outcome at the reports `p` and `s`, then every outcome at a report `p` of the
first voter is in the half-space through `p` that points away from `s`. -/
theorem normal (hF : Rule F) {p s : Division 3} (hs : F p s = p) (q : Division 3) :
    inner3 p s (F p q) ≤ 0 := by
  refine nonpos_of_small (sqd_nonneg p (F p q)) fun t h0 h1 => ?_
  have h1' : 0 ≤ 1 - t := by linarith
  have e : (F p q).mix p (1 - t) h1' (by linarith) = p.mix (F p q) t h0.le h1.le := by
    apply Division.ext
    ext j
    simp only [Division.mix]
    ring
  have h2 : F p ((F p q).mix p (1 - t) h1' (by linarith)) =
      (F p q).mix p (1 - t) h1' (by linarith) :=
    hF.swap.star (p := q) (q := p) (z := F p q) rfl h1' (by linarith)
  rw [e] at h2
  have h3 := hF.right p s (p.mix (F p q) t h0.le h1.le)
  rw [hs, h2, sqd_mix] at h3
  linarith

end Rule

/-! ## The divisions of the proof -/

/-- The division with the shares `x`, `y` and `z`. -/
def div3 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x + y + z = 1) : Division 3 where
  share := ![x, y, z]
  share_nonneg j := by
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
  sum_share := by
    rw [Fin.sum_univ_three]
    exact h

/-- The rule selects the mean of two unit divisions. -/
def Mean (F : Division 3 → Division 3 → Division 3) : Prop :=
  ∀ i j k : Fin 3, (F (unitDivision i) (unitDivision j)).share k =
    1 / 2 * ((unitDivision i).share k + (unitDivision j).share k)

theorem Mean.swap {F : Division 3 → Division 3 → Division 3} (hM : Mean F) :
    Mean fun p q => F q p :=
  fun i j k => by rw [hM, add_comm]

/-- `(1/2, 1/2, 0)`. -/
def m₁ : Division 3 :=
  div3 (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `(1/2, 0, 1/2)`. -/
def m₂ : Division 3 :=
  div3 (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `(1/3, 1/3, 1/3)`. -/
def g : Division 3 :=
  div3 (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `(2/3, 1/3, 0)`. -/
def p₁ : Division 3 :=
  div3 (2 / 3) (1 / 3) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `(2/3, 0, 1/3)`. -/
def p₂ : Division 3 :=
  div3 (2 / 3) 0 (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The mean of `g` and `p₁`. -/
def n₁ : Division 3 := g.mix p₁ (1 / 2) (by norm_num) (by norm_num)

/-- The mean of `g` and `p₂`. -/
def n₂ : Division 3 := g.mix p₂ (1 / 2) (by norm_num) (by norm_num)

/-! ## The contradiction -/

section Contradiction

variable {F : Division 3 → Division 3 → Division 3}

theorem outcome_m₁ (hF : Rule F) (hM : Mean F) :
    F m₁ (unitDivision 0) = m₁ ∧ F m₁ (unitDivision 1) = m₁ := by
  have h10 : F (unitDivision 1) (unitDivision 0) = m₁ := by
    refine ext_shares ?_ ?_ ?_ <;> rw [hM] <;> simp [m₁, div3, unitDivision]
  have h01 : F (unitDivision 0) (unitDivision 1) = m₁ := by
    refine ext_shares ?_ ?_ ?_ <;> rw [hM] <;> simp [m₁, div3, unitDivision]
  constructor
  · rw [← h10]
    exact hF.idem _ _
  · rw [← h01]
    exact hF.idem _ _

theorem outcome_m₂ (hF : Rule F) (hM : Mean F) :
    F m₂ (unitDivision 0) = m₂ ∧ F m₂ (unitDivision 2) = m₂ := by
  have h20 : F (unitDivision 2) (unitDivision 0) = m₂ := by
    refine ext_shares ?_ ?_ ?_ <;> rw [hM] <;> simp [m₂, div3, unitDivision]
  have h02 : F (unitDivision 0) (unitDivision 2) = m₂ := by
    refine ext_shares ?_ ?_ ?_ <;> rw [hM] <;> simp [m₂, div3, unitDivision]
  constructor
  · rw [← h20]
    exact hF.idem _ _
  · rw [← h02]
    exact hF.idem _ _

/-- All outcomes at the report `m₁` are on the line through `m₁` and `e_2`. -/
theorem line₁ (hF : Rule F) (hM : Mean F) (q : Division 3) :
    (F m₁ q).share 0 = (F m₁ q).share 1 := by
  obtain ⟨h0, h1⟩ := outcome_m₁ hF hM
  have h0 := hF.normal h0 q
  have h1 := hF.normal h1 q
  generalize F m₁ q = x at *
  simp [inner3, m₁, div3, unitDivision] at h0 h1
  linarith

/-- All outcomes at the report `m₂` are on the line through `m₂` and `e_1`. -/
theorem line₂ (hF : Rule F) (hM : Mean F) (q : Division 3) :
    (F m₂ q).share 0 = (F m₂ q).share 2 := by
  obtain ⟨h0, h2⟩ := outcome_m₂ hF hM
  have h0 := hF.normal h0 q
  have h2 := hF.normal h2 q
  generalize F m₂ q = x at *
  simp [inner3, m₂, div3, unitDivision] at h0 h2
  linarith

theorem outcome_m₁_m₂ (hF : Rule F) (hM : Mean F) : F m₁ m₂ = g := by
  have h1 := line₁ hF hM m₂
  have h2 : (F m₁ m₂).share 0 = (F m₁ m₂).share 2 := line₂ hF.swap hM.swap m₁
  have h3 := sum_shares (F m₁ m₂)
  refine ext_shares ?_ ?_ ?_ <;> simp [g, div3] <;> linarith

/-- The division `g` is the point nearest to `p₂` on the line through `m₁` and `e_2`. -/
theorem outcome_m₁_p₂ (hF : Rule F) (hM : Mean F) : F m₁ p₂ = g := by
  have h1 := line₁ hF hM p₂
  have h3 := sum_shares (F m₁ p₂)
  have h := hF.right m₁ p₂ m₂
  rw [outcome_m₁_m₂ hF hM] at h
  generalize F m₁ p₂ = x at *
  simp [sqd, g, p₂, div3] at h
  have h4 : x.share 2 = 1 - 2 * x.share 0 := by linarith
  rw [← h1, h4] at h
  have h5 : (x.share 0 - 1 / 3) ^ 2 ≤ 0 := by nlinarith
  have h6 : x.share 0 = 1 / 3 :=
    sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h5 (sq_nonneg _)))
  refine ext_shares ?_ ?_ ?_ <;> simp [g, div3] <;> linarith

/-- The division `g` is the point nearest to `p₁` on the line through `m₂` and `e_1`. -/
theorem outcome_p₁_m₂ (hF : Rule F) (hM : Mean F) : F p₁ m₂ = g := by
  have h1 : (F p₁ m₂).share 0 = (F p₁ m₂).share 2 := line₂ hF.swap hM.swap p₁
  have h3 := sum_shares (F p₁ m₂)
  have h := hF.left p₁ m₂ m₁
  rw [outcome_m₁_m₂ hF hM] at h
  generalize F p₁ m₂ = x at *
  simp [sqd, g, p₁, div3] at h
  have h4 : x.share 1 = 1 - 2 * x.share 0 := by linarith
  rw [← h1, h4] at h
  have h5 : (x.share 0 - 1 / 3) ^ 2 ≤ 0 := by nlinarith
  have h6 : x.share 0 = 1 / 3 :=
    sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h5 (sq_nonneg _)))
  refine ext_shares ?_ ?_ ?_ <;> simp [g, div3] <;> linarith

theorem outcome_p₁_unit (hF : Rule F) (hM : Mean F) :
    F p₁ (unitDivision 0) = p₁ := by
  have h := hF.star (outcome_m₁ hF hM).1 (t := 1 / 3) (by norm_num) (by norm_num)
  have e : m₁.mix (unitDivision 0) (1 / 3) (by norm_num) (by norm_num) = p₁ := by
    refine ext_shares ?_ ?_ ?_ <;> simp [Division.mix, m₁, p₁, div3, unitDivision] <;> norm_num
  rwa [e] at h

/-- On `[a, b]`, the convex function `x² - x y` is at most its value at `a` or at `b`. -/
theorem convex_le {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (y : ℝ) :
    x ^ 2 - x * y ≤ a ^ 2 - a * y ∨ x ^ 2 - x * y ≤ b ^ 2 - b * y := by
  rcases le_total (x + a) y with h | h
  · left
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]
  · right
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show (0 : ℝ) ≤ x + b - y by linarith)]

/-- No division satisfies the five bounds. With `N = |x - e_0|²`, `X = 2 x_1 + x_2` and
`Y = x_1 + 2 x_2`, they say that `N ≥ 2/9` and that `X` and `Y` are between `(3 N + 1/6) / 2` and
`N + 1/3`, and `N` is `(2/3) (X² - X Y + Y²)`. -/
theorem bounds_false (x : Division 3) (h1 : sqd p₁ x ≤ 1 / 6) (h2 : sqd p₂ x ≤ 1 / 6)
    (h3 : 1 / 6 ≤ sqd m₁ x) (h4 : 1 / 6 ≤ sqd m₂ x)
    (h5 : 2 / 9 ≤ sqd (unitDivision 0) x) : False := by
  have hsum := sum_shares x
  have h0 : x.share 0 = 1 - x.share 1 - x.share 2 := by linarith
  simp [sqd, p₁, p₂, m₁, m₂, div3, unitDivision, h0] at h1 h2 h3 h4 h5
  generalize x.share 1 = u at *
  generalize x.share 2 = w at *
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * u + w := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = u + 2 * w := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 / 3 * (X ^ 2 - X * Y + Y ^ 2) := ⟨_, rfl⟩
  have hu : u = (2 * X - Y) / 3 := by linarith
  have hw : w = (2 * Y - X) / 3 := by linarith
  subst hu hw
  have a1 : (3 * N + 1 / 6) / 2 ≤ X := by nlinarith
  have a2 : (3 * N + 1 / 6) / 2 ≤ Y := by nlinarith
  have a3 : X ≤ N + 1 / 3 := by nlinarith
  have a4 : Y ≤ N + 1 / 3 := by nlinarith
  have a5 : 2 / 9 ≤ N := by nlinarith
  have a6 : N ≤ 1 / 2 := by linarith
  clear h0 hsum h1 h2 h3 h4 h5 hX hY
  rcases convex_le a1 a3 Y with hx | hx
  · rcases convex_le a2 a4 ((3 * N + 1 / 6) / 2) with hy | hy <;> nlinarith
  · rcases convex_le a2 a4 (N + 1 / 3) with hy | hy <;> nlinarith

theorem rule_false (hF : Rule F) (hM : Mean F) : False := by
  have e₁ : F p₁ m₂ = g := outcome_p₁_m₂ hF hM
  have e₂ : F m₁ p₂ = g := outcome_m₁_p₂ hF hM
  have n₂_option : F n₂ p₂ = n₂ := hF.star e₂ _ _
  have n₁_option : F p₁ n₁ = n₁ := hF.swap.star (p := m₂) (q := p₁) e₁ _ _
  refine bounds_false (F p₁ p₂) ?_ ?_ ?_ ?_ ?_
  · refine (hF.left p₁ p₂ n₂).trans (le_of_eq ?_)
    rw [n₂_option]
    simp [sqd, n₂, p₁, p₂, g, div3, Division.mix]
    norm_num
  · refine (hF.right p₁ p₂ n₁).trans (le_of_eq ?_)
    rw [n₁_option]
    simp [sqd, n₁, p₁, p₂, g, div3, Division.mix]
    norm_num
  · refine le_trans (le_of_eq ?_) (hF.left m₁ p₂ p₁)
    rw [e₂]
    simp [sqd, m₁, g, div3]
    norm_num
  · refine le_trans (le_of_eq ?_) (hF.right p₁ m₂ p₂)
    rw [e₁]
    simp [sqd, m₂, g, div3]
    norm_num
  · refine le_trans (le_of_eq ?_) (hF.right p₁ (unitDivision 0) p₂)
    rw [outcome_p₁_unit hF hM]
    simp [sqd, p₁, div3, unitDivision]
    norm_num

end Contradiction

/-! ## The challenge -/

/-- The environment with two voters, three projects and the `ℓ_2` norm. -/
abbrev env : Environment := lpEnvironment 2 3 2 (by norm_num)

theorem disutility_le_iff (p q p' q' : Division 3) :
    env.disutility p q ≤ env.disutility p' q' ↔ sqd p q ≤ sqd p' q' := by
  have key : ∀ p q : Division 3, env.disutility p q = Real.sqrt (sqd p q) := by
    intro p q
    refine (lpNorm_apply (m := 3) (p := 2) (by norm_num) (p.diff q)).trans ?_
    rw [Real.sqrt_eq_rpow, Fin.sum_univ_three]
    simp only [Real.rpow_two, sq_abs]
    rfl
  rw [key, key, Real.sqrt_le_sqrt_iff (sqd_nonneg _ _)]

theorem solution : Stmt_solution := by
  rintro ⟨-, h⟩
  obtain ⟨A, hA, hU, hP⟩ := h env (lpEnvironment_valid two_pos three_pos (by norm_num))
    ⟨lpEnvironment_isLp 2 3 (by norm_num), le_refl 3, le_refl 2⟩
  refine rule_false (F := fun p q => A (![p, q] : Fin 2 → Division 3)) ⟨?_, ?_, ?_⟩ ?_
  · intro p q r
    have h := (disutility_le_iff _ _ _ _).mp (hA (![p, q] : Fin 2 → Division 3) (0 : Fin 2) r)
    have e : Function.update (![p, q] : Fin 2 → Division 3) 0 r = ![r, q] := by
      ext i
      fin_cases i <;> rfl
    exact e ▸ h
  · intro p q r
    have h := (disutility_le_iff _ _ _ _).mp (hA (![p, q] : Fin 2 → Division 3) (1 : Fin 2) r)
    have e : Function.update (![p, q] : Fin 2 → Division 3) 1 r = ![p, r] := by
      ext i
      fin_cases i <;> rfl
    exact e ▸ h
  · intro p
    have e : (![p, p] : Fin 2 → Division 3) = fun _ => p := by
      ext i
      fin_cases i <;> rfl
    change A (![p, p] : Fin 2 → Division 3) = p
    rw [e]
    exact hU p
  · intro i j k
    have h := hP (![unitDivision i, unitDivision j] : Fin 2 → Division 3) (fun v => by
      change Fin 2 at v
      fin_cases v
      · exact ⟨i, rfl⟩
      · exact ⟨j, rfl⟩) k
    refine h.trans ?_
    change 1 / ((2 : ℕ) : ℝ) * ∑ v : Fin 2,
      ((![unitDivision i, unitDivision j] : Fin 2 → Division 3) v).share k = _
    rw [Fin.sum_univ_two]
    norm_num

end LoopGT.BudgetAggregation.ProportionalUnanimousL2Refutation
