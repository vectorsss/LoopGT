module

public import LoopGT.Domains.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration
public import LoopGT.Domains.BudgetAggregation.Lemmas.Lp
public import LoopGT.Domains.BudgetAggregation.Lemmas.Dictatorship

/-!
# Calibration of `efficient_strategyproof_dictatorship`: helper lemmas

The `ℓ_2` distance as a sum of squares, and the rotated median of three divisions of three
projects.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration

open LoopGT.BudgetAggregation Environment

/-! ## The `ℓ_2` distance -/

theorem sqDist_nonneg {m : ℕ} (p q : Division m) : 0 ≤ sqDist p q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem disutility_eq_sqrt {E : Environment} (hE : E.IsLp 2) (p q : Division E.numProjects) :
    E.disutility p q = Real.sqrt (sqDist p q) := by
  rw [disutility, hE, Real.sqrt_eq_rpow, sqDist]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two, sq_abs]
  rfl

theorem disutility_le_iff {E : Environment} (hE : E.IsLp 2) (p q p' q' : Division E.numProjects) :
    E.disutility p q ≤ E.disutility p' q' ↔ sqDist p q ≤ sqDist p' q' := by
  rw [disutility_eq_sqrt hE, disutility_eq_sqrt hE, Real.sqrt_le_sqrt_iff (sqDist_nonneg _ _)]

theorem disutility_lt_iff {E : Environment} (hE : E.IsLp 2) (p q p' q' : Division E.numProjects) :
    E.disutility p q < E.disutility p' q' ↔ sqDist p q < sqDist p' q' := by
  rw [← not_le, ← not_le, disutility_le_iff hE]

theorem strategyProof_iff {E : Environment} (hE : E.IsLp 2) (A : E.Mechanism) :
    E.StrategyProof A ↔ ∀ P i r, sqDist (P i) (A P) ≤ sqDist (P i) (A (Function.update P i r)) :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => disutility_le_iff hE _ _ _ _

theorem paretoEfficient_iff {E : Environment} (hE : E.IsLp 2) (A : E.Mechanism) :
    E.ParetoEfficient A ↔ ∀ P : E.Profile, ¬ ∃ q : Division E.numProjects,
      (∀ i, sqDist (P i) q ≤ sqDist (P i) (A P)) ∧ ∃ i, sqDist (P i) q < sqDist (P i) (A P) := by
  simp only [ParetoEfficient, IsParetoEfficientAt, disutility_le_iff hE, disutility_lt_iff hE]

/-- The `ℓ_p` distance of two unit divisions is `2^(1/p)`. -/
theorem disutility_unitDivision {E : Environment} {p : ℝ} (hE : E.IsLp p) (hp : 0 < p)
    {j k : Fin E.numProjects} (hjk : j ≠ k) :
    E.disutility (unitDivision j) (unitDivision k) = 2 ^ (1 / p) := by
  have h : ∀ i, |((unitDivision j).diff (unitDivision k)).1 i| ^ p =
      (if i = j then 1 else 0) + (if i = k then 1 else 0) := by
    intro i
    simp only [Division.diff, unitDivision, Pi.sub_apply]
    by_cases hj : i = j
    · subst hj
      simp [hjk]
    · by_cases hk : i = k
      · subst hk
        simp [hj]
      · simp [hj, hk, Real.zero_rpow hp.ne']
  rw [disutility, hE, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
  simp
  norm_num

theorem euclidean_isLp (n m : ℕ) : (euclidean n m).IsLp 2 := by
  intro v
  change ‖(WithLp.toLp 2 v.1 : EuclideanSpace ℝ (Fin m))‖ = _
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs]

theorem euclidean_valid {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : (euclidean n m).Valid := by
  refine ⟨hn, hm, fun v h => ?_⟩
  have h0 : (WithLp.toLp 2 v.1 : EuclideanSpace ℝ (Fin m)) = 0 := norm_eq_zero.mp h
  exact Subtype.ext (congrArg WithLp.ofLp h0)

/-- A mechanism whose outcome is always the report of some voter is Pareto efficient. -/
theorem paretoEfficient_of_report {E : Environment} (hV : E.Valid) {A : E.Mechanism}
    (hA : ∀ P, ∃ D, A P = P D) : E.ParetoEfficient A := by
  rintro P ⟨q, hq, i, hi⟩
  obtain ⟨D, hD⟩ := hA P
  have h := hq D
  rw [hD, disutility_self] at h
  have hPq := hV.eq_of_disutility_eq_zero (h.antisymm (disutility_nonneg _ _))
  rw [hD, hPq] at hi
  exact lt_irrefl _ hi

/-! ## The median of three numbers -/

/-- The median of three real numbers. -/
def med (a b c : ℝ) : ℝ :=
  max (min a b) (min (max a b) c)

theorem med_spec (a b c : ℝ) :
    (med a b c = a ∧ (b ≤ a ∧ a ≤ c ∨ c ≤ a ∧ a ≤ b)) ∨
      (med a b c = b ∧ (a ≤ b ∧ b ≤ c ∨ c ≤ b ∧ b ≤ a)) ∨
        (med a b c = c ∧ (a ≤ c ∧ c ≤ b ∨ b ≤ c ∧ c ≤ a)) := by
  unfold med
  rcases le_total a b with h | h <;> rcases le_total b c with h' | h' <;>
    rcases le_total a c with h'' | h'' <;> simp [*]

theorem med_rotate (a b c : ℝ) : med a b c = med b c a := by
  rcases med_spec a b c with ⟨h, h1 | h1⟩ | ⟨h, h1 | h1⟩ | ⟨h, h1 | h1⟩ <;>
    rcases med_spec b c a with ⟨h', h2 | h2⟩ | ⟨h', h2 | h2⟩ | ⟨h', h2 | h2⟩ <;>
    linarith

theorem med_self_left (a b : ℝ) : med a a b = a := by
  rcases med_spec a a b with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, h1 | h1⟩ <;> linarith

/-- Replacing the first number does not move the median closer to it. -/
theorem sq_med_le (a a' b c : ℝ) : (a - med a b c) ^ 2 ≤ (a - med a' b c) ^ 2 := by
  rw [sq_le_sq]
  rcases med_spec a b c with ⟨h, h1 | h1⟩ | ⟨h, h1 | h1⟩ | ⟨h, h1 | h1⟩ <;>
    rcases med_spec a' b c with ⟨h', h2 | h2⟩ | ⟨h', h2 | h2⟩ | ⟨h', h2 | h2⟩ <;>
    rw [h, h'] <;>
    first
    | (rw [sub_self, abs_zero]; exact abs_nonneg _)
    | (rw [abs_le]; constructor <;>
        rcases abs_cases (a - a') with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
        rcases abs_cases (a - b) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
        rcases abs_cases (a - c) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> linarith)

/-- Two of the three numbers are not on the same side of the median as `y`. -/
theorem med_sides (a b c y : ℝ) :
    ((a - med a b c) * (y - med a b c) ≤ 0 ∧ (b - med a b c) * (y - med a b c) ≤ 0) ∨
      ((a - med a b c) * (y - med a b c) ≤ 0 ∧ (c - med a b c) * (y - med a b c) ≤ 0) ∨
        ((b - med a b c) * (y - med a b c) ≤ 0 ∧ (c - med a b c) * (y - med a b c) ≤ 0) := by
  rcases med_spec a b c with ⟨h, h1 | h1⟩ | ⟨h, h1 | h1⟩ | ⟨h, h1 | h1⟩ <;> rw [h] <;>
    rcases le_total y (med a b c) with hy | hy <;> rw [h] at hy <;>
    first
    | (left; constructor <;> nlinarith)
    | (right; left; constructor <;> nlinarith)
    | (right; right; constructor <;> nlinarith)

/-! ## The rotated median -/

/-- The share of the project `2`. -/
def third (p : Division 3) : ℝ := p.share 2

/-- The difference of the shares of the projects `0` and `1`. -/
def gap (p : Division 3) : ℝ := p.share 0 - p.share 1

theorem sum_three (p : Division 3) : p.share 0 + p.share 1 + p.share 2 = 1 := by
  rw [← Fin.sum_univ_three]
  exact p.sum_share

theorem sqDist_three (p q : Division 3) :
    sqDist p q = 3 / 2 * (third p - third q) ^ 2 + 1 / 2 * (gap p - gap q) ^ 2 := by
  have hp : p.share 2 = 1 - p.share 0 - p.share 1 := by linarith [sum_three p]
  have hq : q.share 2 = 1 - q.share 0 - q.share 1 := by linarith [sum_three q]
  rw [sqDist, Fin.sum_univ_three, third, third, gap, gap, hp, hq]
  ring

theorem eq_of_third_gap {p q : Division 3} (hs : third p = third q) (ht : gap p = gap q) :
    p = q := by
  simp only [third, gap] at hs ht
  have hp := sum_three p
  have hq := sum_three q
  ext j
  fin_cases j
  · change p.share 0 = q.share 0
    linarith
  · change p.share 1 = q.share 1
    linarith
  · exact hs

theorem third_nonneg (p : Division 3) : 0 ≤ third p := p.share_nonneg 2

theorem third_add_gap_le (p : Division 3) : third p + gap p ≤ 1 := by
  have h := sum_three p
  have h1 := p.share_nonneg 1
  simp only [third, gap]
  linarith

theorem third_sub_gap_le (p : Division 3) : third p - gap p ≤ 1 := by
  have h := sum_three p
  have h0 := p.share_nonneg 0
  simp only [third, gap]
  linarith

theorem med_add_med_le {s s' s'' t t' t'' : ℝ} (h : s + t ≤ 1) (h' : s' + t' ≤ 1)
    (h'' : s'' + t'' ≤ 1) : med s s' s'' + med t t' t'' ≤ 1 := by
  rcases med_spec s s' s'' with ⟨e, h1 | h1⟩ | ⟨e, h1 | h1⟩ | ⟨e, h1 | h1⟩ <;>
    rcases med_spec t t' t'' with ⟨e', h2 | h2⟩ | ⟨e', h2 | h2⟩ | ⟨e', h2 | h2⟩ <;>
    linarith

theorem med_neg (a b c : ℝ) : med (-a) (-b) (-c) = -med a b c := by
  rcases med_spec a b c with ⟨h, h1 | h1⟩ | ⟨h, h1 | h1⟩ | ⟨h, h1 | h1⟩ <;>
    rcases med_spec (-a) (-b) (-c) with ⟨h', h2 | h2⟩ | ⟨h', h2 | h2⟩ | ⟨h', h2 | h2⟩ <;>
    linarith

theorem med_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ med a b c := by
  rcases med_spec a b c with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

/-- The division with the share `s` of the project `2` and the difference `t` of the others. -/
def ofCoords (s t : ℝ) (hs : 0 ≤ s) (h : s + t ≤ 1) (h' : s - t ≤ 1) : Division 3 where
  share := ![(1 - s + t) / 2, (1 - s - t) / 2, s]
  share_nonneg j := by
    fin_cases j
    · change 0 ≤ (1 - s + t) / 2
      linarith
    · change 0 ≤ (1 - s - t) / 2
      linarith
    · exact hs
  sum_share := by
    rw [Fin.sum_univ_three]
    change (1 - s + t) / 2 + (1 - s - t) / 2 + s = 1
    ring

/-- The rotated median `M` of three divisions of three projects. -/
def rotMed (p q r : Division 3) : Division 3 :=
  ofCoords (med (third p) (third q) (third r)) (med (gap p) (gap q) (gap r))
    (med_nonneg (third_nonneg p) (third_nonneg q) (third_nonneg r))
    (med_add_med_le (third_add_gap_le p) (third_add_gap_le q) (third_add_gap_le r))
    (by
      have h := med_add_med_le (third_sub_gap_le p) (third_sub_gap_le q) (third_sub_gap_le r)
      rw [med_neg] at h
      linarith)

theorem third_rotMed (p q r : Division 3) :
    third (rotMed p q r) = med (third p) (third q) (third r) := rfl

theorem gap_rotMed (p q r : Division 3) :
    gap (rotMed p q r) = med (gap p) (gap q) (gap r) := by
  change (1 - _ + _) / 2 - (1 - _ - _) / 2 = _
  ring

theorem rotMed_rotate (p q r : Division 3) : rotMed p q r = rotMed q r p := by
  refine eq_of_third_gap ?_ ?_
  · rw [third_rotMed, third_rotMed, med_rotate]
  · rw [gap_rotMed, gap_rotMed, med_rotate]

theorem rotMed_self_left (p q : Division 3) : rotMed p p q = p := by
  refine eq_of_third_gap ?_ ?_
  · rw [third_rotMed, med_self_left]
  · rw [gap_rotMed, med_self_left]

theorem sqDist_rotMed_le (p p' q r : Division 3) :
    sqDist p (rotMed p q r) ≤ sqDist p (rotMed p' q r) := by
  rw [sqDist_three, sqDist_three, third_rotMed, third_rotMed, gap_rotMed, gap_rotMed]
  linarith [sq_med_le (third p) (third p') (third q) (third r),
    sq_med_le (gap p) (gap p') (gap q) (gap r)]

theorem sqDist_rotMed_le' (p q q' r : Division 3) :
    sqDist q (rotMed p q r) ≤ sqDist q (rotMed p q' r) := by
  rw [rotMed_rotate p q r, rotMed_rotate p q' r]
  exact sqDist_rotMed_le _ _ _ _

theorem sqDist_rotMed_le'' (p q r r' : Division 3) :
    sqDist r (rotMed p q r) ≤ sqDist r (rotMed p q r') := by
  rw [rotMed_rotate p q r, rotMed_rotate p q r']
  exact sqDist_rotMed_le' _ _ _ _

/-- A voter on the far side of the outcome `M` from `x`, in both coordinates, for whom `x` is no
worse than `M`: then `x = M`. -/
theorem eq_of_sides {p x M : Division 3} (hs : (third p - third M) * (third x - third M) ≤ 0)
    (ht : (gap p - gap M) * (gap x - gap M) ≤ 0) (h : sqDist p x ≤ sqDist p M) : x = M := by
  rw [sqDist_three, sqDist_three] at h
  have h1 : 3 / 2 * (third x - third M) ^ 2 + 1 / 2 * (gap x - gap M) ^ 2 ≤ 0 := by nlinarith
  have h2 : third x - third M = 0 := by
    rw [← sq_eq_zero_iff]
    nlinarith [sq_nonneg (third x - third M), sq_nonneg (gap x - gap M)]
  have h3 : gap x - gap M = 0 := by
    rw [← sq_eq_zero_iff]
    nlinarith [sq_nonneg (third x - third M), sq_nonneg (gap x - gap M)]
  exact eq_of_third_gap (sub_eq_zero.mp h2) (sub_eq_zero.mp h3)

/-- The rotated median is Pareto efficient. -/
theorem eq_rotMed {p q r x : Division 3} (hp : sqDist p x ≤ sqDist p (rotMed p q r))
    (hq : sqDist q x ≤ sqDist q (rotMed p q r)) (hr : sqDist r x ≤ sqDist r (rotMed p q r)) :
    x = rotMed p q r := by
  have hs := med_sides (third p) (third q) (third r) (third x)
  have ht := med_sides (gap p) (gap q) (gap r) (gap x)
  rw [← third_rotMed] at hs
  rw [← gap_rotMed] at ht
  rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨s1, s2⟩ <;>
    rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩ | ⟨t1, t2⟩ <;>
    first
    | exact eq_of_sides s1 t1 hp
    | exact eq_of_sides s1 t1 hq
    | exact eq_of_sides s2 t1 hq
    | exact eq_of_sides s1 t2 hq
    | exact eq_of_sides s2 t2 hr

end LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration
