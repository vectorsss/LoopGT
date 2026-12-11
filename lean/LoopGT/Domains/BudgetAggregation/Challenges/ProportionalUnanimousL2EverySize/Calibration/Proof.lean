module

public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousL2EverySize.Calibration
public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousL2EverySize.Calibration.Basic

/-!
# Calibration of `proportional_unanimous_l2_every_size`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`. Helper lemmas are in
`Calibration/Basic.lean`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousL2EverySize.Calibration

open LoopGT.BudgetAggregation Environment

/-! ## The environments of the question -/

theorem euclidean_environmentClass {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) :
    environmentClass (euclidean n m) :=
  ⟨euclidean_isLp n m, hm, hn⟩

theorem witness : Stmt_witness :=
  ⟨euclidean_valid (by norm_num) (by norm_num), euclidean_environmentClass le_rfl le_rfl⟩

theorem exists_environmentClass : LoopGT.Witness family environmentClass :=
  ⟨_, witness⟩

/-- For one voter her report is a mechanism with the three properties. -/
theorem report_isCounterexample :
    IsCounterexample (euclidean 1 3) (fun P => P (0 : Fin 1)) := by
  have hD : (euclidean 1 3).Dictatorship (fun P => P (0 : Fin 1)) := ⟨(0 : Fin 1), fun _ => rfl⟩
  refine ⟨hD.weaklyGroupStrategyProof.strategyProof, hD.unanimous, fun P _ j => ?_⟩
  change _ = 1 / ((1 : ℕ) : ℝ) * ∑ i : Fin 1, (P i).share j
  rw [Fin.sum_univ_one]
  norm_num

theorem range : Stmt_range :=
  ⟨fun _ _ => ⟨fun h => ⟨h.2.2.2, h.2.2.1⟩, fun h =>
      ⟨euclidean_valid (by omega) (by omega), euclidean_environmentClass h.1 h.2⟩⟩,
    euclidean_valid one_pos three_pos, report_isCounterexample⟩

/-- An environment with the `ℓ_p` norm for `p ≠ 2` is not in the class. -/
theorem not_environmentClass_of_isLp {E : Environment} {p : ℝ} (hE : E.IsLp p) (hp : 0 < p)
    (hp2 : p ≠ 2) : ¬ environmentClass E := by
  rintro ⟨h2, hm, -⟩
  have hjk : (⟨0, by omega⟩ : Fin E.numProjects) ≠ ⟨1, by omega⟩ := by simp
  have h := (disutility_unitDivision hE hp hjk).symm.trans
    (disutility_unitDivision h2 two_pos hjk)
  rw [Real.rpow_right_inj two_pos (by norm_num)] at h
  apply hp2
  field_simp at h
  linarith

/-- The environment with two voters, three projects and the maximum norm. -/
def maxEnvironment : Environment where
  numVoters := 2
  numProjects := 3
  norm := normSeminorm ℝ (diffSpace 3)

theorem maxEnvironment_not_environmentClass : ¬ environmentClass maxEnvironment := by
  intro h
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h1 : maxEnvironment.disutility (unitDivision (0 : Fin 3)) (unitDivision (1 : Fin 3)) =
      2 ^ (1 / 2 : ℝ) := disutility_unitDivision h.1 two_pos h01
  have h2 : maxEnvironment.disutility (unitDivision (0 : Fin 3)) (unitDivision (1 : Fin 3)) ≤
      1 := by
    change ‖(unitDivision (0 : Fin 3)).share - (unitDivision (1 : Fin 3)).share‖ ≤ 1
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    fin_cases j <;> simp [unitDivision]
  have h3 : (1 : ℝ) < 2 ^ (1 / 2 : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
  linarith

theorem maxEnvironment_valid : maxEnvironment.Valid :=
  ⟨by decide, by decide, fun v h => norm_eq_zero.mp (show ‖v‖ = 0 from h)⟩

theorem euclideanOnly : Stmt_euclideanOnly := by
  refine ⟨fun E _ hE p q => disutility_eq_sqrt hE.1 p q, ?_, ?_, maxEnvironment,
    maxEnvironment_valid, fun _ => rfl, rfl, rfl, maxEnvironment_not_environmentClass⟩
  · have h3 : (1 : ℝ) ≤ 3 := by norm_num
    have hLp := lpEnvironment_isLp 2 3 h3
    exact ⟨lpEnvironment 2 3 3 h3, lpEnvironment_valid (by norm_num) (by norm_num) h3, hLp,
      hLp.strictlyConvex (by norm_num), rfl, rfl,
      not_environmentClass_of_isLp hLp (by norm_num) (by norm_num)⟩
  · have hLp := lpEnvironment_isLp 2 3 le_rfl
    exact ⟨lpEnvironment 2 3 1 le_rfl, lpEnvironment_valid (by norm_num) (by norm_num) le_rfl, hLp,
      rfl, rfl, not_environmentClass_of_isLp hLp (by norm_num) (by norm_num)⟩

/-! ## The whole statement -/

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

theorem everyPair : Stmt_everyPair := by
  constructor
  · rintro ⟨-, h⟩ n m hn hm ⟨A, hA, hU, hP⟩
    exact h (euclidean n m) (euclidean_valid (by omega) (by omega))
      (euclidean_environmentClass hn hm) A
      ⟨(strategyProof_iff (euclidean_isLp n m) A).mpr hA, hU,
        (proportional_iff (E := euclidean n m) A).mpr hP⟩
  · intro h
    refine ⟨exists_environmentClass, fun E _ hE A ⟨hA, hU, hP⟩ => ?_⟩
    exact h E.numVoters E.numProjects hE.2.2 hE.2.1
      ⟨A, (strategyProof_iff hE.1 A).mp hA, hU, (proportional_iff A).mp hP⟩

/-! ## Two voters -/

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

theorem exactProportions : Stmt_exactProportions := by
  refine ⟨rotatedMedian, rotatedMedian_strategyProof, fun p => rotMed_self_left p _, ?_, ?_, ?_⟩
  · intro P hP j hj
    obtain ⟨a, ha⟩ := hP (0 : Fin 2)
    obtain ⟨b, hb⟩ := hP (1 : Fin 2)
    change Fin 3 at a b j
    change 0 < ∑ i : Fin 2, (P i).share j at hj
    rw [Fin.sum_univ_two, ha, hb] at hj
    rw [rotatedMedian_unit P a b ha hb j]
    fin_cases a <;> fin_cases b <;> fin_cases j <;> simp [unitDivision] at hj ⊢
  · intro P hP i
    obtain ⟨a, ha⟩ := hP (0 : Fin 2)
    obtain ⟨b, hb⟩ := hP (1 : Fin 2)
    change Fin 3 at a b
    have key : ∀ c : Fin 3, c = a ∨ c = b →
        sqDist (unitDivision c) (rotatedMedian P) <
          sqDist (unitDivision c) (unitDivision (c + 1)) := by
      intro c hc
      simp only [sqDist, Fin.sum_univ_three, rotatedMedian_unit P a b ha hb]
      rcases hc with rfl | rfl
      · fin_cases c <;> fin_cases b <;> simp [unitDivision] <;> norm_num
      · fin_cases a <;> fin_cases c <;> simp [unitDivision] <;> norm_num
    change Fin 2 at i
    fin_cases i
    · refine ⟨unitDivision (a + 1), ?_⟩
      rw [disutility_lt_iff (euclidean_isLp 2 3)]
      change sqDist (P (0 : Fin 2)) _ < sqDist (P (0 : Fin 2)) _
      rw [ha]
      exact key a (Or.inl rfl)
    · refine ⟨unitDivision (b + 1), ?_⟩
      rw [disutility_lt_iff (euclidean_isLp 2 3)]
      change sqDist (P (1 : Fin 2)) _ < sqDist (P (1 : Fin 2)) _
      rw [hb]
      exact key b (Or.inr rfl)
  · rintro ⟨-, -, hP⟩
    have h := proportional_share_two hP 0 2 0
    rw [rotatedMedian_unit _ 0 2 rfl rfl] at h
    simp [unitDivision] at h

/-! ## The mean and the first mixed report -/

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

/-- A voter who wants `e_a`, against the report `e_b`, does not move the mean closer to `e_a`. -/
theorem sqDist_mean_unit_le {m : ℕ} (a b : Fin m) (r : Division m) :
    sqDist (unitDivision a) (mean (unitDivision a) (unitDivision b)) ≤
      sqDist (unitDivision a) (mean r (unitDivision b)) := by
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := r.share_nonneg j
  have h1 : r.share j ≤ 1 := by
    rw [← r.sum_share]
    exact Finset.single_le_sum (fun k _ => r.share_nonneg k) (Finset.mem_univ j)
  simp only [mean, unitDivision]
  split_ifs <;> nlinarith

theorem sqDist_mean_unit_le' {m : ℕ} (a b : Fin m) (r : Division m) :
    sqDist (unitDivision b) (mean (unitDivision a) (unitDivision b)) ≤
      sqDist (unitDivision b) (mean (unitDivision a) r) := by
  rw [mean_comm (unitDivision a), mean_comm (unitDivision a)]
  exact sqDist_mean_unit_le b a r

/-- The mean of the two reports, as a mechanism. -/
def meanRule : (euclidean 2 3).Mechanism := fun P => mean (P (0 : Fin 2)) (P (1 : Fin 2))

theorem meanRule_proportional : (euclidean 2 3).Proportional meanRule := by
  intro P _ j
  change 1 / 2 * ((P (0 : Fin 2)).share j + (P (1 : Fin 2)).share j) =
    1 / ((2 : ℕ) : ℝ) * ∑ i : Fin 2, (P i).share j
  rw [Fin.sum_univ_two]
  norm_num

/-- At a single-minded profile no voter gains by any report against the mean. -/
theorem meanRule_le (P : (euclidean 2 3).Profile) (hP : (euclidean 2 3).SingleMinded P)
    (i : Fin 2) (r : Division 3) :
    sqDist (P i) (meanRule P) ≤ sqDist (P i) (meanRule (Function.update P i r)) := by
  obtain ⟨a, ha⟩ := hP (0 : Fin 2)
  obtain ⟨b, hb⟩ := hP (1 : Fin 2)
  fin_cases i
  · simpa [meanRule, ha, hb] using sqDist_mean_unit_le a b r
  · simpa [meanRule, ha, hb] using sqDist_mean_unit_le' a b r

theorem meanRule_not_isCounterexample : ¬ IsCounterexample (euclidean 2 3) meanRule := by
  rintro ⟨hA, -, -⟩
  rw [strategyProof_iff (euclidean_isLp 2 3)] at hA
  have h := hA ![ofShares (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num),
    unitDivision (0 : Fin 3)] (0 : Fin 2) (unitDivision (1 : Fin 3))
  simp [sqDist, Fin.sum_univ_three, meanRule, mean, ofShares, unitDivision] at h
  norm_num at h

/-- The report is a unit division. -/
def IsCorner (p : Division 3) : Prop := ∃ j, p = unitDivision j

open Classical in
/-- The first mixed report `F`. -/
def firstMixed : (euclidean 2 3).Mechanism := fun P =>
  if ¬ IsCorner (P (0 : Fin 2)) then P (0 : Fin 2)
  else if ¬ IsCorner (P (1 : Fin 2)) then P (1 : Fin 2)
  else meanRule P

theorem firstMixed_of_singleMinded {P : (euclidean 2 3).Profile}
    (hP : (euclidean 2 3).SingleMinded P) : firstMixed P = meanRule P := by
  have h0 : IsCorner (P (0 : Fin 2)) := hP (0 : Fin 2)
  have h1 : IsCorner (P (1 : Fin 2)) := hP (1 : Fin 2)
  simp [firstMixed, h0, h1]

theorem firstMixed_unanimous : (euclidean 2 3).Unanimous firstMixed := by
  intro p
  change Division 3 at p
  by_cases h : IsCorner p
  · simp [firstMixed, h, meanRule, mean_self]
  · simp [firstMixed, h]

theorem firstMixed_proportional : (euclidean 2 3).Proportional firstMixed := by
  intro P hP j
  rw [firstMixed_of_singleMinded hP]
  exact meanRule_proportional P hP j

/-- Against `F` no voter gains by reporting a unit division. -/
theorem firstMixed_le (P : (euclidean 2 3).Profile) (i : Fin 2) (k : Fin 3) :
    sqDist (P i) (firstMixed P) ≤
      sqDist (P i) (firstMixed (Function.update P i (unitDivision k))) := by
  have hk : IsCorner (unitDivision k) := ⟨k, rfl⟩
  have self : ∀ p q : Division 3, sqDist p p ≤ sqDist p q := fun p q => by
    simpa [sqDist] using sqDist_nonneg p q
  by_cases h : IsCorner (P (0 : Fin 2)) ∧ IsCorner (P (1 : Fin 2))
  · have hP : (euclidean 2 3).SingleMinded P := by
      intro i
      change Fin 2 at i
      fin_cases i
      · exact h.1
      · exact h.2
    have hP' : (euclidean 2 3).SingleMinded (Function.update P i (unitDivision k)) := by
      intro l
      by_cases hl : l = i
      · subst hl
        exact ⟨k, Function.update_self ..⟩
      · rw [Function.update_of_ne hl]
        exact hP l
    rw [firstMixed_of_singleMinded hP, firstMixed_of_singleMinded hP']
    exact meanRule_le P hP i _
  · rw [not_and] at h
    fin_cases i
    · by_cases h0 : IsCorner (P (0 : Fin 2))
      · simp [firstMixed, h0, h h0, hk]
      · simpa [firstMixed, h0] using self (P (0 : Fin 2)) _
    · by_cases h0 : IsCorner (P (0 : Fin 2))
      · simpa [firstMixed, h0, h h0] using self (P (1 : Fin 2)) _
      · simp [firstMixed, h0]

theorem firstMixed_not_isCounterexample : ¬ IsCounterexample (euclidean 2 3) firstMixed := by
  rintro ⟨hA, -, -⟩
  rw [strategyProof_iff (euclidean_isLp 2 3)] at hA
  let r : Division 3 := ofShares (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  let P : (euclidean 2 3).Profile := ![unitDivision (0 : Fin 3), unitDivision (1 : Fin 3)]
  have hr : ¬ IsCorner r := by
    rintro ⟨j, hj⟩
    have h1 := congrArg (fun p : Division 3 => p.share 0) hj
    fin_cases j <;> simp [r, ofShares, unitDivision] at h1
    norm_num at h1
  have hP : (euclidean 2 3).SingleMinded P := by
    intro i
    change Fin 2 at i
    fin_cases i
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(1 : Fin 3), rfl⟩
  have h := hA P (0 : Fin 2) r
  have h' : firstMixed (Function.update P (0 : Fin 2) r) = r := by
    simp [firstMixed, hr]
  rw [h', firstMixed_of_singleMinded hP] at h
  simp [P, r, sqDist, Fin.sum_univ_three, meanRule, mean, ofShares, unitDivision] at h
  norm_num at h

theorem everyReport : Stmt_everyReport := by
  refine ⟨⟨meanRule, fun p => mean_self p, meanRule_proportional, fun P hP i r => ?_,
    meanRule_not_isCounterexample⟩, ⟨firstMixed, firstMixed_unanimous, firstMixed_proportional,
    fun P i k => ?_, firstMixed_not_isCounterexample⟩, report_isCounterexample⟩
  · rw [disutility_le_iff (euclidean_isLp 2 3)]
    exact meanRule_le P hP i r
  · rw [disutility_le_iff (euclidean_isLp 2 3)]
    exact firstMixed_le P i k

/-! ## The nearer unit division -/

/-- The unit division nearer to the only report. -/
def nearestUnit : (euclidean 1 2).Mechanism := fun P =>
  if 1 / 2 ≤ (P (0 : Fin 1)).share 0 then unitDivision (0 : Fin 2) else unitDivision (1 : Fin 2)

theorem sqDist_two (p q : Division 2) : sqDist p q = 2 * (p.share 0 - q.share 0) ^ 2 := by
  have hp := p.sum_share
  have hq := q.sum_share
  rw [Fin.sum_univ_two] at hp hq
  rw [sqDist, Fin.sum_univ_two, show p.share 1 = 1 - p.share 0 by linarith,
    show q.share 1 = 1 - q.share 0 by linarith]
  ring

theorem nearestUnit_strategyProof : (euclidean 1 2).StrategyProof nearestUnit := by
  rw [strategyProof_iff (euclidean_isLp 1 2)]
  intro P i r
  change Fin 1 at i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [sqDist_two, sqDist_two]
  unfold nearestUnit
  split_ifs <;> simp [unitDivision] <;> nlinarith

theorem nearestUnit_proportional : (euclidean 1 2).Proportional nearestUnit := by
  intro P hP j
  obtain ⟨a, ha⟩ := hP (0 : Fin 1)
  change Fin 2 at a j
  change _ = 1 / ((1 : ℕ) : ℝ) * ∑ i : Fin 1, (P i).share j
  rw [Fin.sum_univ_one, nearestUnit, ha]
  fin_cases a <;> fin_cases j <;> simp [unitDivision] <;> norm_num

theorem everyDivision : Stmt_everyDivision := by
  refine ⟨nearestUnit, nearestUnit_strategyProof, nearestUnit_proportional, fun j => ?_, ?_⟩
  · fin_cases j <;> simp [nearestUnit, unitDivision]
    norm_num
  · rintro ⟨-, hU, -⟩
    have h := congrArg (fun p : Division 2 => p.share 0) (hU (mean (unitDivision (1 : Fin 2))
      (mean (unitDivision (0 : Fin 2)) (unitDivision (1 : Fin 2)))))
    simp [nearestUnit, mean, unitDivision] at h
    norm_num at h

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

theorem weakVersions : Stmt_weakVersions := by
  let p : Division 3 := ofShares (1 / 4) 0 (by norm_num) le_rfl (by norm_num)
  let p' : Division 3 := ofShares 0 (1 / 4) le_rfl (by norm_num) (by norm_num)
  let q : Division 3 := ofShares (1 / 8) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
  let P : box.Profile := ![p, p']
  have hlt : ∀ i, box.disutility (P i) q < box.disutility (P i) (boxMedian P) := by
    intro i
    change Fin 2 at i
    rw [box_disutility, box_disutility]
    fin_cases i <;> simp [boxMedian, boxMed, P, p, p', q, ofShares, med] <;> norm_num [abs_lt]
  refine ⟨box_valid, boxMedian, ⟨boxMedian_strategyProof, boxMedian_unanimous,
    boxMedian_proportional⟩, fun h => ?_, fun h => ?_⟩
  · exact h P ⟨q, fun i => (hlt i).le, (0 : Fin 2), hlt _⟩
  · obtain ⟨i, -, hi⟩ := h P Finset.univ (fun _ => q) ⟨(0 : Fin 2), Finset.mem_univ _⟩
    have hout : boxMedian (box.jointReport P Finset.univ fun _ => q) = q := by
      rw [jointReport_univ]
      exact boxMedian_unanimous q
    rw [hout] at hi
    exact absurd hi (not_le.mpr (hlt i))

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

theorem changedMedian_isCounterexample : IsCounterexample box changedMedian := by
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

theorem anyFunction : Stmt_anyFunction := by
  refine ⟨box_valid, changedMedian, changedMedian_isCounterexample, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · have h1 := h starProfile (Equiv.swap (0 : Fin 2) (1 : Fin 2))
    rw [changedMedian_of_star isStar_starProfile, changedMedian_of_not fun h' =>
      pStar_ne_unit 0 (h'.1.symm.trans (by simp [starProfile]))] at h1
    have h2 := congrArg (fun p : Division 3 => p.share 1) h1
    simp [boxMedian, boxMed, starProfile, pStar, half, ofShares, unitDivision, med] at h2
    norm_num at h2
  · let Q : box.Profile := ![ofShares (1 / 4) 0 (by norm_num) le_rfl (by norm_num),
      unitDivision (1 : Fin 3)]
    have hQ : ¬ IsStar Q := by
      intro h'
      have h1 := congrArg (fun p : Division 3 => p.share 0) h'.1
      simp [Q, pStar, ofShares] at h1
    have h1 := h (Equiv.swap (0 : Fin 3) (1 : Fin 3)) starProfile Q ?_ (0 : Fin 3)
    · rw [changedMedian_of_star isStar_starProfile, changedMedian_of_not hQ] at h1
      simp [Q, boxMedian, boxMed, half, ofShares, unitDivision, med] at h1
      norm_num at h1
    · intro i j
      change Fin 2 at i
      change Fin 3 at j
      have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      fin_cases i <;> fin_cases j <;>
        simp [Q, starProfile, pStar, ofShares, unitDivision, h2]
  · obtain ⟨δ, hδ, hQ⟩ := h starProfile (1 / 4) (by norm_num)
    obtain ⟨t, ht, htδ, ht4⟩ : ∃ t : ℝ, 0 < t ∧ t < δ ∧ t ≤ 1 / 4 :=
      ⟨min (δ / 2) (1 / 4), by positivity, (min_le_left _ _).trans_lt (by linarith),
        min_le_right _ _⟩
    let r : Division 3 := ofShares 0 (1 / 4 - t) le_rfl (by linarith) (by linarith)
    have hr : ¬ IsStar ![r, unitDivision (0 : Fin 3)] := by
      intro h'
      have h1 : 1 / 4 - t = 1 / 4 := congrArg (fun p : Division 3 => p.share 1) h'.1
      linarith
    have h1 := hQ ![r, unitDivision (0 : Fin 3)] ?_ (1 : Fin 3)
    · rw [changedMedian_of_star isStar_starProfile, changedMedian_of_not hr] at h1
      have h2 : (boxMedian ![r, unitDivision (0 : Fin 3)]).share (1 : Fin 3) = 1 / 4 - t := by
        have h3 : (unitDivision (0 : Fin 3)).share 1 = 0 := by simp [unitDivision]
        change med (1 / 4 - t) ((unitDivision (0 : Fin 3)).share 1) (1 / 2) = 1 / 4 - t
        rw [h3]
        rcases med_spec (1 / 4 - t) 0 (1 / 2) with ⟨e, h | h⟩ | ⟨e, h | h⟩ | ⟨e, h | h⟩ <;> linarith
      rw [h2, abs_lt] at h1
      have h3 : half.share (1 : Fin 3) = 1 / 2 := rfl
      rw [h3] at h1
      linarith [h1.1]
    · intro i j
      change Fin 2 at i
      change Fin 3 at j
      fin_cases i
      · change |r.share j - pStar.share j| < δ
        fin_cases j
        · change |(0 : ℝ) - 0| < δ
          rwa [sub_self, abs_zero]
        · change |1 / 4 - t - 1 / 4| < δ
          rw [abs_lt]
          constructor <;> linarith
        · change |1 - 0 - (1 / 4 - t) - (1 - 0 - 1 / 4)| < δ
          rw [abs_lt]
          constructor <;> linarith
      · change |(unitDivision (0 : Fin 3)).share j - (unitDivision (0 : Fin 3)).share j| < δ
        rwa [sub_self, abs_zero]

/-! ## Known cases -/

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

theorem phantom_isCounterexample : IsCounterexample (euclidean 2 2) phantom := by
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

theorem twoProjects : Stmt_twoProjects :=
  ⟨euclidean_valid two_pos two_pos, phantom, phantom_isCounterexample⟩

theorem notTheMean : Stmt_notTheMean := by
  refine ⟨phantom, phantom_isCounterexample, ![unitDivision (1 : Fin 2),
    mean (unitDivision (0 : Fin 2)) (unitDivision (1 : Fin 2))], (0 : Fin 2), ?_⟩
  change _ ≠ 1 / 2 * ∑ i : Fin 2, _
  rw [Fin.sum_univ_two, phantom_share]
  simp [mean, unitDivision, med]

theorem strongerVersions : Stmt_strongerVersions := by
  intro n m hn hm
  have hV : (euclidean n m).Valid := euclidean_valid (by omega) (by omega)
  have hE : (euclidean n m).StrictlyConvex := (euclidean_isLp n m).strictlyConvex one_lt_two
  constructor
  · rintro ⟨A, ⟨hA, -, hP⟩, hPE⟩
    exact hA.not_signProportional hV hE hPE hm hn (hP.signProportional hV)
  · rintro ⟨A, ⟨-, hU, hP⟩, hG⟩
    exact (hG.dictatorship hV hE hU hm).not_signProportional (show 2 ≤ m by omega) hn
      (hP.signProportional hV)

end LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousL2EverySize.Calibration
