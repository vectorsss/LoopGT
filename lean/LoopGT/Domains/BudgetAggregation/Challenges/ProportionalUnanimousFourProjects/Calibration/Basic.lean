module

public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration
public import LoopGT.Domains.BudgetAggregation.Lemmas.Fairness
public import LoopGT.Domains.BudgetAggregation.Lemmas.Lp

/-!
# Calibration of `proportional_unanimous_four_projects`: helper lemmas

The `ℓ_2` distance as a sum of squares, the median of three numbers, the rotated median of three
divisions of three projects, and the box median of two; symmetric norms, the maximum norm and the
weighted maximum norm.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration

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

/-! ## The box median -/

theorem abs_sub_med_le (a a' b c : ℝ) : |a - med a b c| ≤ |a - med a' b c| :=
  sq_le_sq.mp (sq_med_le a a' b c)

theorem med_comm (a b c : ℝ) : med a b c = med b a c := by
  unfold med
  rw [min_comm a b, max_comm a b]

/-- The median lies between the first number and the third. -/
theorem abs_sub_med_le_third (a b c : ℝ) : |a - med a b c| ≤ |a - c| := by
  have h := abs_sub_med_le a c b c
  have h' : med c b c = c := by
    rw [med_rotate, med_rotate, med_self_left]
  rwa [h'] at h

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

/-- The box median `B` of two divisions of three projects. -/
def boxMed (p q : Division 3) : Division 3 :=
  ofShares (med (p.share 0) (q.share 0) (1 / 2)) (med (p.share 1) (q.share 1) (1 / 2))
    (med_nonneg (p.share_nonneg 0) (q.share_nonneg 0) (by norm_num))
    (med_nonneg (p.share_nonneg 1) (q.share_nonneg 1) (by norm_num))
    (med_add_med_le (share_add_share_le p) (share_add_share_le q) (by norm_num))

theorem boxMed_zero (p q : Division 3) :
    (boxMed p q).share 0 = med (p.share 0) (q.share 0) (1 / 2) := rfl

theorem boxMed_one (p q : Division 3) :
    (boxMed p q).share 1 = med (p.share 1) (q.share 1) (1 / 2) := rfl

theorem boxMed_comm (p q : Division 3) : boxMed p q = boxMed q p :=
  eq_of_shares (med_comm _ _ _) (med_comm _ _ _)

theorem boxMed_self (p : Division 3) : boxMed p p = p :=
  eq_of_shares (med_self_left _ _) (med_self_left _ _)

/-- The box median of two unit divisions is their mean. -/
theorem boxMed_unit (a b j : Fin 3) : (boxMed (unitDivision a) (unitDivision b)).share j =
    1 / 2 * ((unitDivision a).share j + (unitDivision b).share j) := by
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    simp [boxMed, ofShares, unitDivision, med] <;> norm_num

theorem box_disutility (p q : Division 3) :
    box.disutility p q = max |p.share 0 - q.share 0| |p.share 1 - q.share 1| := rfl

theorem box_valid : box.Valid := by
  refine ⟨two_pos, three_pos, fun v h => ?_⟩
  have h0 : ((v.1 0, v.1 1) : ℝ × ℝ) = 0 := norm_eq_zero.mp h
  have h1 : v.1 0 = 0 := congrArg Prod.fst h0
  have h2 : v.1 1 = 0 := congrArg Prod.snd h0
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

theorem box_boxMed_le (p p' q : Division 3) :
    box.disutility p (boxMed p q) ≤ box.disutility p (boxMed p' q) :=
  max_le_max (abs_sub_med_le _ _ _ _) (abs_sub_med_le _ _ _ _)

/-- A voter likes the box median at least as much as `(1/2, 1/2, 0)`. -/
theorem box_boxMed_le_half (p q h : Division 3) (h0 : h.share 0 = 1 / 2) (h1 : h.share 1 = 1 / 2) :
    box.disutility p (boxMed p q) ≤ box.disutility p h := by
  rw [box_disutility, box_disutility, h0, h1]
  exact max_le_max (abs_sub_med_le_third _ _ _) (abs_sub_med_le_third _ _ _)


/-! ## Symmetric norms -/

theorem sum_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : ℝ → ℝ) (v w : Fin m → ℝ)
    (h : ∀ j, w j = v (σ j)) : ∑ j, f (w j) = ∑ j, f (v j) := by
  simp only [h]
  exact Equiv.sum_comp σ (fun j => f (v j))

/-- Every `ℓ_p` norm is symmetric. -/
theorem projectSymmetric_of_isLp {E : Environment} {p : ℝ} (hE : E.IsLp p) :
    ProjectSymmetric E := by
  intro σ v w h
  rw [hE, hE, sum_comp_perm σ (fun x => |x| ^ p) v.1 w.1 h]

/-- The maximum norm of a vector whose coordinates are those of another, permuted. -/
theorem pi_norm_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (v w : Fin m → ℝ)
    (h : ∀ j, w j = v (σ j)) : ‖w‖ = ‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun j => ?_)
  · rw [h]
    exact norm_le_pi_norm v (σ j)
  · have : v j = w (σ.symm j) := by rw [h, Equiv.apply_symm_apply]
    rw [this]
    exact norm_le_pi_norm w _

theorem maxNorm_norm (n m : ℕ) (v : diffSpace m) : (maxNorm n m).norm v = ‖v.1‖ := rfl

theorem maxNorm_valid {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : (maxNorm n m).Valid :=
  ⟨hn, hm, fun _ h => Subtype.ext (norm_eq_zero.mp h)⟩

theorem maxNorm_projectSymmetric (n m : ℕ) : ProjectSymmetric (maxNorm n m) :=
  fun σ v w h => pi_norm_comp_perm σ v.1 w.1 h

/-- The maximum norm of a vector of `ℝ^4`, from bounds on its coordinates. -/
theorem pi_norm_eq_of {f : Fin 4 → ℝ} {c : ℝ} (hc : 0 ≤ c) (j : Fin 4) (hj : |f j| = c)
    (h : ∀ k, |f k| ≤ c) : ‖f‖ = c :=
  le_antisymm ((pi_norm_le_iff_of_nonneg hc).mpr h) (hj ▸ norm_le_pi_norm f j)

theorem maxNorm_not_isLp {n : ℕ} {p : ℝ} (hp : 1 ≤ p) : ¬ (maxNorm n 4).IsLp p := by
  intro hE
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h1 := disutility_unitDivision hE (by linarith) h01
  have h2 : (maxNorm n 4).disutility (unitDivision (0 : Fin 4)) (unitDivision (1 : Fin 4)) ≤ 1 := by
    change ‖(unitDivision (0 : Fin 4)).share - (unitDivision (1 : Fin 4)).share‖ ≤ 1
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    fin_cases j <;> simp [unitDivision]
  have h3 : (1 : ℝ) < 2 ^ (1 / p) := Real.one_lt_rpow one_lt_two (by positivity)
  linarith

theorem maxNorm_not_strictlyConvex (n : ℕ) : ¬ (maxNorm n 4).StrictlyConvex := by
  intro hE
  let x := (unitDivision (0 : Fin 4)).diff (unitDivision (1 : Fin 4))
  let y := (unitDivision (0 : Fin 4)).diff (unitDivision (2 : Fin 4))
  have hx : (maxNorm n 4).norm x = 1 := by
    refine pi_norm_eq_of zero_le_one 0 ?_ fun k => ?_
    · simp [x, Division.diff, unitDivision]
    · fin_cases k <;> simp [x, Division.diff, unitDivision]
  have hy : (maxNorm n 4).norm y = 1 := by
    refine pi_norm_eq_of zero_le_one 0 ?_ fun k => ?_
    · simp [y, Division.diff, unitDivision]
    · fin_cases k <;> simp [y, Division.diff, unitDivision]
  have hxy : x ≠ y := by
    intro h
    have h1 := congrArg (fun v : diffSpace 4 => v.1 1) h
    simp [x, y, Division.diff, unitDivision] at h1
  have hm : (maxNorm n 4).norm ((1 / 2 : ℝ) • (x + y)) = 1 := by
    refine pi_norm_eq_of zero_le_one 0 ?_ fun k => ?_
    · simp [x, y, Division.diff, unitDivision]
      norm_num
    · fin_cases k <;> simp [x, y, Division.diff, unitDivision] <;> norm_num [abs_div]
  exact (hE x y hx hy hxy).ne hm

/-! ## The weighted maximum norm -/

/-- The weights of the weighted maximum norm. -/
def weight (k j : Fin 4) : ℝ := if j = k then 2 else 1

theorem weightedMax_norm (n : ℕ) (k : Fin 4) (v : diffSpace 4) :
    (weightedMax n k).norm v = ‖fun j => weight k j * v.1 j‖ := by
  change ‖Matrix.mulVec (Matrix.diagonal fun j => if j = k then (2 : ℝ) else 1) v.1‖ = _
  congr 1
  ext j
  rw [Matrix.mulVec_diagonal]
  rfl

theorem weightedMax_valid {n : ℕ} (hn : 0 < n) (k : Fin 4) : (weightedMax n k).Valid := by
  refine ⟨hn, by norm_num, fun v h => ?_⟩
  rw [weightedMax_norm] at h
  have h0 := norm_eq_zero.mp h
  ext j
  have h1 := congrFun h0 j
  have hw : weight k j ≠ 0 := by unfold weight; split_ifs <;> norm_num
  simpa [hw] using h1

theorem weightedMax_perm (n : ℕ) (k : Fin 4) (σ : Equiv.Perm (Fin 4)) (v w : diffSpace 4)
    (hσ : σ k = k) (h : ∀ j, w.1 j = v.1 (σ j)) :
    (weightedMax n k).norm w = (weightedMax n k).norm v := by
  rw [weightedMax_norm, weightedMax_norm]
  refine pi_norm_comp_perm σ _ _ fun j => ?_
  have hw : weight k (σ j) = weight k j := by
    unfold weight
    congr 1
    exact propext ⟨fun h' => σ.injective (h'.trans hσ.symm), fun h' => h' ▸ hσ⟩
  rw [h, hw]

theorem weightedMax_not_projectSymmetric (n : ℕ) (k : Fin 4) :
    ¬ ProjectSymmetric (weightedMax n k) := by
  intro hS
  let j : Fin 4 := k + 1
  let l : Fin 4 := k + 2
  have hjk : j ≠ k := by fin_cases k <;> decide
  have hlk : l ≠ k := by fin_cases k <;> decide
  have hjl : j ≠ l := by fin_cases k <;> decide
  let v := (unitDivision j).diff (unitDivision l)
  let w := (unitDivision k).diff (unitDivision l)
  have h := hS (Equiv.swap k j) v w fun i => by
    by_cases hik : i = k
    · rw [hik, Equiv.swap_apply_left]
      simp [v, w, Division.diff, unitDivision, hlk.symm, hjl]
    · by_cases hij : i = j
      · rw [hij, Equiv.swap_apply_right]
        simp [v, w, Division.diff, unitDivision, hjk, hjk.symm, hjl, hlk.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hik hij]
        simp [v, w, Division.diff, unitDivision, hik, hij]
  rw [weightedMax_norm, weightedMax_norm] at h
  have hw : ‖fun i => weight k i * w.1 i‖ = 2 := by
    refine pi_norm_eq_of zero_le_two k ?_ fun i => ?_
    · simp [w, weight, Division.diff, unitDivision, hlk.symm]
    · by_cases hik : i = k
      · subst hik
        simp [w, weight, Division.diff, unitDivision, hlk.symm]
      · by_cases hil : i = l
        · subst hil
          simp [w, weight, Division.diff, unitDivision, hlk]
        · simp [w, weight, Division.diff, unitDivision, hik, hil]
  have hv : ‖fun i => weight k i * v.1 i‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    by_cases hik : i = k
    · subst hik
      simp [v, weight, Division.diff, unitDivision, hjk.symm, hlk.symm]
    · by_cases hij : i = j
      · subst hij
        simp [v, weight, Division.diff, unitDivision, hik, hjl]
      · by_cases hil : i = l
        · subst hil
          simp [v, weight, Division.diff, unitDivision, hik, hjl.symm]
        · simp [v, weight, Division.diff, unitDivision, hij, hil]
  linarith

end LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration
