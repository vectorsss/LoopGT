module

public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration.Basic

/-!
# Calibration of `proportional_unanimous_four_projects`: the mechanisms

Proportionality written out, and the mechanisms of the calibration with their properties: the
rotated median, the box median and the changed box median, the phantom median, and the report of
the one voter.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration

open LoopGT.BudgetAggregation Environment

/-! ## Proportionality -/

/-- Proportionality, with the projects of the voters given by a function. -/
theorem proportional_iff {E : Environment} (A : E.Mechanism) :
    E.Proportional A ↔ ∀ (c : Fin E.numVoters → Fin E.numProjects) (j : Fin E.numProjects),
      (A fun i => unitDivision (c i)).share j =
        ((Finset.univ.filter fun i => c i = j).card : ℝ) / (E.numVoters : ℝ) := by
  have key : ∀ (c : Fin E.numVoters → Fin E.numProjects) (j : Fin E.numProjects),
      1 / (E.numVoters : ℝ) * ∑ i, (unitDivision (c i)).share j =
        ((Finset.univ.filter fun i => c i = j).card : ℝ) / (E.numVoters : ℝ) := by
    intro c j
    simp only [unitDivision, Finset.sum_boole, eq_comm (a := j)]
    ring
  constructor
  · intro h c j
    rw [h _ fun i => ⟨c i, rfl⟩, key]
  · intro h P hP j
    choose c hc using hP
    obtain rfl : P = fun i => unitDivision (c i) := funext hc
    rw [h, key]

theorem proportional_share_two {m : ℕ} {A : (euclidean 2 m).Mechanism}
    (hA : (euclidean 2 m).Proportional A) (a b j : Fin m) :
    (A ![unitDivision a, unitDivision b]).share j =
      1 / 2 * ((unitDivision a).share j + (unitDivision b).share j) := by
  have h := hA ![unitDivision a, unitDivision b] (fun i => ?_) j
  · rw [h]
    change 1 / ((2 : ℕ) : ℝ) * ∑ i : Fin 2,
      ((![unitDivision a, unitDivision b] : Fin 2 → Division m) i).share j = _
    rw [Fin.sum_univ_two]
    norm_num
  · change Fin 2 at i
    fin_cases i
    · exact ⟨a, rfl⟩
    · exact ⟨b, rfl⟩

/-- A permutation of two voters is the identity or the exchange. -/
theorem perm_two (σ : Equiv.Perm (Fin 2)) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have h : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1 <;> simp_all

/-- A mechanism of two voters that is symmetric in their reports is anonymous. -/
theorem anonymous_of_comm {E : Environment} (hn : E.numVoters = 2) {A : E.Mechanism}
    (f : Division E.numProjects → Division E.numProjects → Division E.numProjects)
    (hf : ∀ p q, f p q = f q p) (hA : ∀ P, A P = f (P ⟨0, by omega⟩) (P ⟨1, by omega⟩)) :
    E.Anonymous A := by
  obtain ⟨n, m, N⟩ := E
  change n = 2 at hn
  subst hn
  intro P σ
  rw [hA, hA]
  rcases perm_two σ with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · change f (P (σ 0)) (P (σ 1)) = f (P 0) (P 1)
    rw [h0, h1]
  · change f (P (σ 0)) (P (σ 1)) = f (P 0) (P 1)
    rw [h0, h1, hf]

/-! ## The rotated median -/

/-- The rotated median `R` of two reports and `(1/3, 1/3, 1/3)`. -/
def rotatedMedian : (euclidean 2 3).Mechanism := fun P =>
  rotMed (P (0 : Fin 2)) (P (1 : Fin 2))
    (ofCoords (1 / 3) 0 (by norm_num) (by norm_num) (by norm_num))

theorem rotatedMedian_strategyProof : (euclidean 2 3).StrategyProof rotatedMedian := by
  rw [strategyProof_iff (euclidean_isLp 2 3)]
  intro P i r
  change Fin 2 at i
  fin_cases i
  · simpa [rotatedMedian] using sqDist_rotMed_le (P (0 : Fin 2)) r _ _
  · simpa [rotatedMedian] using sqDist_rotMed_le' _ (P (1 : Fin 2)) r _

/-- The outcome of `R` at two unit divisions, as shares. -/
theorem rotatedMedian_unit (P : (euclidean 2 3).Profile) (a b : Fin 3)
    (ha : P (0 : Fin 2) = unitDivision a) (hb : P (1 : Fin 2) = unitDivision b) (j : Fin 3) :
    (rotatedMedian P).share j = if a = b then (if j = a then 1 else 0) else
      if a = 2 ∨ b = 2 then 1 / 3 else if j = 2 then 0 else 1 / 2 := by
  unfold rotatedMedian
  rw [ha, hb]
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    simp [rotMed, ofCoords, third, gap, unitDivision, med] <;> norm_num

theorem rotMed_comm (p q r : Division 3) : rotMed p q r = rotMed q p r := by
  refine eq_of_third_gap ?_ ?_
  · rw [third_rotMed, third_rotMed, med_comm]
  · rw [gap_rotMed, gap_rotMed, med_comm]

theorem rotatedMedian_anonymous : (euclidean 2 3).Anonymous rotatedMedian :=
  anonymous_of_comm rfl (fun p q => rotMed p q
    (ofCoords (1 / 3) 0 (by norm_num) (by norm_num) (by norm_num))) (fun p q => rotMed_comm p q _)
    fun _ => rfl

theorem rotatedMedian_unanimous : (euclidean 2 3).Unanimous rotatedMedian :=
  fun p => rotMed_self_left p _

theorem rotatedMedian_signProportional : (euclidean 2 3).SignProportional rotatedMedian := by
  intro P hP j hj
  obtain ⟨a, ha⟩ := hP (0 : Fin 2)
  obtain ⟨b, hb⟩ := hP (1 : Fin 2)
  change Fin 3 at a b j
  change 0 < ∑ i : Fin 2, (P i).share j at hj
  rw [Fin.sum_univ_two, ha, hb] at hj
  rw [rotatedMedian_unit P a b ha hb j]
  fin_cases a <;> fin_cases b <;> fin_cases j <;> simp [unitDivision] at hj ⊢

theorem rotatedMedian_not_proportional : ¬ (euclidean 2 3).Proportional rotatedMedian := by
  intro hP
  have h := proportional_share_two hP 0 2 0
  rw [rotatedMedian_unit _ 0 2 rfl rfl] at h
  simp [unitDivision] at h

/-! ## The mean -/

/-- The mean of two divisions. -/
def mean {m : ℕ} (p q : Division m) : Division m where
  share j := 1 / 2 * (p.share j + q.share j)
  share_nonneg j := by
    have h := p.share_nonneg j
    have h' := q.share_nonneg j
    positivity
  sum_share := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, p.sum_share, q.sum_share]
    norm_num

theorem mean_comm {m : ℕ} (p q : Division m) : mean p q = mean q p := by
  ext j
  change 1 / 2 * (p.share j + q.share j) = 1 / 2 * (q.share j + p.share j)
  ring

theorem mean_self {m : ℕ} (p : Division m) : mean p p = p := by
  ext j
  change 1 / 2 * (p.share j + p.share j) = p.share j
  ring

/-! ## The box median -/

/-- The box median `B` as a mechanism. -/
def boxMedian : box.Mechanism := fun P => boxMed (P (0 : Fin 2)) (P (1 : Fin 2))

theorem boxMedian_strategyProof : box.StrategyProof boxMedian := by
  intro P i r
  change Fin 2 at i
  fin_cases i
  · simpa [boxMedian] using box_boxMed_le (P (0 : Fin 2)) r (P (1 : Fin 2))
  · have h := box_boxMed_le (P (1 : Fin 2)) r (P (0 : Fin 2))
    rw [boxMed_comm, boxMed_comm r] at h
    simpa [boxMedian] using h

theorem boxMedian_unanimous : box.Unanimous boxMedian := fun p => boxMed_self p

theorem boxMedian_proportional : box.Proportional boxMedian := by
  intro P hP j
  obtain ⟨a, ha⟩ := hP (0 : Fin 2)
  obtain ⟨b, hb⟩ := hP (1 : Fin 2)
  change _ = 1 / ((2 : ℕ) : ℝ) * ∑ i : Fin 2, (P i).share j
  rw [Fin.sum_univ_two, boxMedian, ha, hb]
  exact (boxMed_unit a b j).trans (by norm_num)

/-! ## The changed box median -/

/-- The report `p* = (0, 1/4, 3/4)`. -/
def pStar : Division 3 := ofShares 0 (1 / 4) le_rfl (by norm_num) (by norm_num)

/-- The division `(1/2, 1/2, 0)`. -/
def half : Division 3 := ofShares (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)

theorem pStar_ne_unit (j : Fin 3) : pStar ≠ unitDivision j := by
  intro h
  have h1 := congrArg (fun p : Division 3 => p.share 1) h
  fin_cases j <;> simp [pStar, ofShares, unitDivision] at h1

/-- The profile is `(p*, e_0)`. -/
def IsStar (P : box.Profile) : Prop :=
  P (0 : Fin 2) = pStar ∧ P (1 : Fin 2) = unitDivision (0 : Fin 3)

open Classical in
/-- The changed box median `B'`. -/
def changedMedian : box.Mechanism := fun P => if IsStar P then half else boxMedian P

theorem changedMedian_of_star {P : box.Profile} (h : IsStar P) : changedMedian P = half :=
  ite_eq_left h

theorem changedMedian_of_not {P : box.Profile} (h : ¬ IsStar P) :
    changedMedian P = boxMedian P :=
  ite_eq_right h

/-- `B` is at least as good as `(1/2, 1/2, 0)` for every voter. -/
theorem boxMedian_le_half (P : box.Profile) (i : Fin box.numVoters) :
    box.disutility (P i) (boxMedian P) ≤ box.disutility (P i) half := by
  change Fin 2 at i
  fin_cases i
  · exact box_boxMed_le_half _ _ half rfl rfl
  · change box.disutility (P (1 : Fin 2)) (boxMed _ _) ≤ _
    rw [boxMed_comm]
    exact box_boxMed_le_half _ _ half rfl rfl

/-- At `(p*, e_0)` no voter gains by another report that `B` answers. -/
theorem half_le_boxMedian {P : box.Profile} (h : IsStar P) (i : Fin box.numVoters)
    (r : Division 3) :
    box.disutility (P i) half ≤ box.disutility (P i) (boxMedian (Function.update P i r)) := by
  change Fin 2 at i
  fin_cases i
  · have h1 : box.disutility pStar half ≤
        box.disutility pStar (boxMed r (unitDivision (0 : Fin 3))) := by
      rw [box_disutility, box_disutility, boxMed_zero]
      have hm : 1 / 2 ≤ med (r.share 0) ((unitDivision (0 : Fin 3)).share 0) (1 / 2) := by
        have h2 : (unitDivision (0 : Fin 3)).share 0 = 1 := by simp [unitDivision]
        rw [h2]
        rcases med_spec (r.share 0) 1 (1 / 2) with ⟨e, h | h⟩ | ⟨e, h | h⟩ | ⟨e, h | h⟩ <;> linarith
      refine le_trans ?_ (le_max_left _ _)
      have h3 : pStar.share 0 = 0 := rfl
      rw [h3, zero_sub (med _ _ _), abs_neg (med _ _ _), abs_of_nonneg (by linarith :
        0 ≤ med (r.share 0) ((unitDivision (0 : Fin 3)).share 0) (1 / 2))]
      refine le_trans ?_ hm
      simp [pStar, half, ofShares]
      norm_num [abs_le]
    simpa [boxMedian, h.1, h.2] using h1
  · have h1 : box.disutility (unitDivision (0 : Fin 3)) half ≤
        box.disutility (unitDivision (0 : Fin 3)) (boxMed pStar r) := by
      rw [box_disutility, box_disutility, boxMed_zero]
      have h3 : pStar.share 0 = 0 := rfl
      have h2 : (unitDivision (0 : Fin 3)).share 0 = 1 := by simp [unitDivision]
      have hm : med (pStar.share 0) (r.share 0) (1 / 2) ≤ 1 / 2 := by
        rw [h3]
        rcases med_spec 0 (r.share 0) (1 / 2) with ⟨e, h | h⟩ | ⟨e, h | h⟩ | ⟨e, h | h⟩ <;> linarith
      refine le_trans ?_ (le_max_left _ _)
      rw [h2, abs_of_nonneg (by linarith : 0 ≤ 1 - med (pStar.share 0) (r.share 0) (1 / 2))]
      refine le_trans ?_ (by linarith : 1 / 2 ≤ 1 - med (pStar.share 0) (r.share 0) (1 / 2))
      simp [half, ofShares, unitDivision]
      norm_num [abs_le]
    simpa [boxMedian, h.1, h.2] using h1

theorem changedMedian_strategyProof : box.StrategyProof changedMedian := by
  intro P i r
  by_cases h : IsStar P <;> by_cases h' : IsStar (Function.update P i r)
  · rw [changedMedian_of_star h, changedMedian_of_star h']
  · rw [changedMedian_of_star h, changedMedian_of_not h']
    exact half_le_boxMedian h i r
  · rw [changedMedian_of_not h, changedMedian_of_star h']
    exact boxMedian_le_half P i
  · rw [changedMedian_of_not h, changedMedian_of_not h']
    exact boxMedian_strategyProof P i r

theorem changedMedian_isProportionalRule : IsProportionalRule box changedMedian := by
  refine ⟨changedMedian_strategyProof, fun p => ?_, fun P hP j => ?_⟩
  · have hp : ¬ IsStar fun _ => p := fun h => pStar_ne_unit 0 (h.1.symm.trans h.2)
    rw [changedMedian_of_not hp]
    exact boxMedian_unanimous p
  · rw [changedMedian_of_not fun h => ?_]
    · exact boxMedian_proportional P hP j
    · obtain ⟨a, ha⟩ := hP (0 : Fin 2)
      exact pStar_ne_unit a (h.1.symm.trans ha)

/-- The profile `(p*, e_0)`. -/
def starProfile : box.Profile := ![pStar, unitDivision (0 : Fin 3)]

theorem isStar_starProfile : IsStar starProfile := ⟨rfl, rfl⟩

theorem changedMedian_not_anonymous : ¬ box.Anonymous changedMedian := by
  intro h
  have h1 := h starProfile (Equiv.swap (0 : Fin 2) (1 : Fin 2))
  rw [changedMedian_of_star isStar_starProfile, changedMedian_of_not fun h' =>
    pStar_ne_unit 0 (h'.1.symm.trans (by simp [starProfile]))] at h1
  have h2 := congrArg (fun p : Division 3 => p.share 1) h1
  simp [boxMedian, boxMed, starProfile, pStar, half, ofShares, unitDivision, med] at h2
  norm_num at h2

/-! ## The phantom median -/

/-- The division of two projects with the share `a` of the project `0`. -/
def ofShare (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) : Division 2 where
  share := ![a, 1 - a]
  share_nonneg j := by
    fin_cases j
    · exact ha
    · change 0 ≤ 1 - a
      linarith
  sum_share := by
    rw [Fin.sum_univ_two]
    change a + (1 - a) = 1
    ring

theorem share_le_one (p : Division 2) : p.share 0 ≤ 1 := by
  have h := p.sum_share
  rw [Fin.sum_univ_two] at h
  linarith [p.share_nonneg 1]

theorem sqDist_two (p q : Division 2) : sqDist p q = 2 * (p.share 0 - q.share 0) ^ 2 := by
  have hp := p.sum_share
  have hq := q.sum_share
  rw [Fin.sum_univ_two] at hp hq
  rw [sqDist, Fin.sum_univ_two, show p.share 1 = 1 - p.share 0 by linarith,
    show q.share 1 = 1 - q.share 0 by linarith]
  ring

/-- The uniform phantom mechanism for two voters and two projects. -/
def phantom : (euclidean 2 2).Mechanism := fun P =>
  ofShare (med ((P (0 : Fin 2)).share 0) ((P (1 : Fin 2)).share 0) (1 / 2))
    (med_nonneg ((P (0 : Fin 2)).share_nonneg 0) ((P (1 : Fin 2)).share_nonneg 0) (by norm_num))
    (by
      have h := med_add_med_le (s'' := 1 / 2) (t := 0) (t' := 0) (t'' := 1 / 2)
        (by linarith [share_le_one (P (0 : Fin 2))]) (by linarith [share_le_one (P (1 : Fin 2))])
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≤ 1)
      rwa [med_self_left, add_zero] at h)

theorem phantom_share (P : (euclidean 2 2).Profile) : (phantom P).share (0 : Fin 2) =
    med ((P (0 : Fin 2)).share 0) ((P (1 : Fin 2)).share 0) (1 / 2) := rfl

theorem phantom_isProportionalRule : IsProportionalRule (euclidean 2 2) phantom := by
  refine ⟨?_, fun p => ?_, fun P hP j => ?_⟩
  · rw [strategyProof_iff (euclidean_isLp 2 2)]
    intro P i r
    rw [sqDist_two, sqDist_two, phantom_share, phantom_share]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    change Fin 2 at i
    fin_cases i
    · simpa using sq_med_le ((P (0 : Fin 2)).share 0) (r.share 0) ((P (1 : Fin 2)).share 0) (1 / 2)
    · have h := sq_med_le ((P (1 : Fin 2)).share 0) (r.share 0) ((P (0 : Fin 2)).share 0) (1 / 2)
      rw [med_comm, med_comm (r.share 0)] at h
      simpa using h
  · have h0 : (phantom fun _ => p).share (0 : Fin 2) = p.share 0 := med_self_left _ _
    have h1 := (phantom fun _ => p).sum_share
    have h2 := p.sum_share
    change ∑ j : Fin 2, _ = _ at h1
    rw [Fin.sum_univ_two] at h1 h2
    ext j
    change Fin 2 at j
    fin_cases j
    · exact h0
    · change (phantom fun _ => p).share (1 : Fin 2) = p.share 1
      linarith
  · obtain ⟨a, ha⟩ := hP (0 : Fin 2)
    obtain ⟨b, hb⟩ := hP (1 : Fin 2)
    change Fin 2 at a b j
    change _ = 1 / ((2 : ℕ) : ℝ) * ∑ i : Fin 2, (P i).share j
    rw [Fin.sum_univ_two]
    have h0 := phantom_share P
    have h1 : (phantom P).share (1 : Fin 2) = 1 - (phantom P).share (0 : Fin 2) := rfl
    rw [h0] at h1
    rw [ha, hb] at h0 h1 ⊢
    fin_cases j
    · change (phantom P).share (0 : Fin 2) = _
      rw [h0]
      fin_cases a <;> fin_cases b <;> simp [unitDivision, med] <;> norm_num
    · change (phantom P).share (1 : Fin 2) = _
      rw [h1]
      fin_cases a <;> fin_cases b <;> simp [unitDivision, med] <;> norm_num

theorem phantom_anonymous : (euclidean 2 2).Anonymous phantom := by
  refine anonymous_of_comm rfl (fun p q => phantom ![p, q]) (fun p q => ?_) fun P => ?_
  · refine Division.ext (funext fun j => ?_)
    have h : ∀ r : Division 2, r.share 1 = 1 - r.share 0 := fun r => by
      have := r.sum_share
      rw [Fin.sum_univ_two] at this
      linarith
    have h0 : (phantom ![p, q]).share 0 = (phantom ![q, p]).share 0 := by
      rw [phantom_share, phantom_share]
      exact med_comm _ _ _
    fin_cases j
    · exact h0
    · change (phantom ![p, q]).share 1 = (phantom ![q, p]).share 1
      rw [h, h, h0]
  · change phantom P = phantom ![P 0, P 1]
    congr 1
    funext i
    fin_cases i <;> rfl

theorem phantom_not_mean : ∃ (P : (euclidean 2 2).Profile) (j : Fin 2),
    (phantom P).share j ≠ 1 / 2 * ∑ i, (P i).share j := by
  refine ⟨![unitDivision (1 : Fin 2),
    mean (unitDivision (0 : Fin 2)) (unitDivision (1 : Fin 2))], (0 : Fin 2), ?_⟩
  rw [Fin.sum_univ_two, phantom_share]
  simp [mean, unitDivision, med]

end LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration
