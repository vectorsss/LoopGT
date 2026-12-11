module

public import LoopGT.Domains.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration
public import LoopGT.Domains.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration.Basic

/-!
# Calibration of `efficient_strategyproof_dictatorship`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`. Helper lemmas are in
`Calibration/Basic.lean`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration

open LoopGT.BudgetAggregation Environment

/-! ## The environments of the question -/

theorem range : Stmt_range := fun n m =>
  ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨euclidean_isLp n m, h.2, h.1⟩⟩

theorem witness : Stmt_witness :=
  ⟨euclidean_valid (by norm_num) (by norm_num), (range 3 4).mpr ⟨le_rfl, le_rfl⟩⟩

theorem exists_environmentClass : LoopGT.Witness family environmentClass :=
  ⟨_, witness⟩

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

theorem euclideanOnly : Stmt_euclideanOnly := by
  refine ⟨fun E _ hE j k hjk => ?_, ?_, ?_⟩
  · rw [disutility_unitDivision hE.1 two_pos hjk, Real.sqrt_eq_rpow]
  · have h3 : (1 : ℝ) ≤ 3 := by norm_num
    have hLp := lpEnvironment_isLp 3 4 h3
    exact ⟨lpEnvironment 3 4 3 h3, lpEnvironment_valid (by norm_num) (by norm_num) h3, hLp, rfl,
      rfl, hLp.strictlyConvex (by norm_num),
      not_environmentClass_of_isLp hLp (by norm_num) (by norm_num)⟩
  · have hLp := lpEnvironment_isLp 3 4 le_rfl
    exact ⟨lpEnvironment 3 4 1 le_rfl, lpEnvironment_valid (by norm_num) (by norm_num) le_rfl, hLp,
      rfl, rfl, not_environmentClass_of_isLp hLp (by norm_num) (by norm_num)⟩

/-- The environment with three voters, four projects and the maximum norm. -/
def maxEnvironment : Environment where
  numVoters := 3
  numProjects := 4
  norm := normSeminorm ℝ (diffSpace 4)

theorem maxEnvironment_not_environmentClass : ¬ environmentClass maxEnvironment := by
  intro h
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h1 : maxEnvironment.disutility (unitDivision (0 : Fin 4)) (unitDivision (1 : Fin 4)) =
      2 ^ (1 / 2 : ℝ) := disutility_unitDivision h.1 two_pos h01
  have h2 : maxEnvironment.disutility (unitDivision (0 : Fin 4)) (unitDivision (1 : Fin 4)) ≤
      1 := by
    change ‖(unitDivision (0 : Fin 4)).share - (unitDivision (1 : Fin 4)).share‖ ≤ 1
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    fin_cases j <;> simp [unitDivision]
  have h3 : (1 : ℝ) < 2 ^ (1 / 2 : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
  linarith

theorem distanceFormula : Stmt_distanceFormula := by
  refine ⟨fun E _ hE p q => ?_, exists_environmentClass, maxEnvironment, ?_, fun _ => rfl, rfl, rfl,
    maxEnvironment_not_environmentClass⟩
  · rw [disutility_eq_sqrt hE.1, Real.sq_sqrt (sqDist_nonneg p q)]
  · exact ⟨by decide, by decide, fun v h => norm_eq_zero.mp (show ‖v‖ = 0 from h)⟩

/-! ## The whole statement -/

theorem everyPair : Stmt_everyPair := by
  constructor
  · rintro ⟨-, h⟩ n m hn hm A hA hP
    by_contra hD
    exact h (euclidean n m) (euclidean_valid (by omega) (by omega)) ((range n m).mpr ⟨hn, hm⟩) A
      ⟨(strategyProof_iff (euclidean_isLp n m) A).mpr hA,
        (paretoEfficient_iff (euclidean_isLp n m) A).mpr hP, hD⟩
  · intro h
    refine ⟨exists_environmentClass, fun E _ hE A hA => hA.2.2 ?_⟩
    exact h E.numVoters E.numProjects hE.2.2 hE.2.1 A ((strategyProof_iff hE.1 A).mp hA.1)
      ((paretoEfficient_iff hE.1 A).mp hA.2.1)

/-! ## Counterexamples -/

theorem twoVoters : Stmt_twoVoters := by
  rintro m hm A ⟨hA, hP, hD⟩
  have hP0 : ∀ P : (euclidean 2 m).Profile,
      P = (euclidean 2 m).block {(0 : Fin 2)} (P 0) (P 1) := by
    intro P
    funext i
    change Fin 2 at i
    fin_cases i <;> simp [block]
  apply hD
  rcases hA.block_dictatorship_of_paretoEfficient (euclidean_valid two_pos (by omega))
    ((euclidean_isLp 2 m).strictlyConvex one_lt_two) hP hm {(0 : Fin 2)} with h | h
  · exact ⟨(0 : Fin 2), fun P => by rw [hP0 P, h]; simp [block]⟩
  · exact ⟨(1 : Fin 2), fun P => by rw [hP0 P, h]; simp [block]⟩

/-- The rotated median as a mechanism for three voters. -/
def medianMechanism : (euclidean 3 3).Mechanism :=
  fun P => rotMed (P (0 : Fin 3)) (P (1 : Fin 3)) (P (2 : Fin 3))

theorem medianMechanism_strategyProof : (euclidean 3 3).StrategyProof medianMechanism := by
  rw [strategyProof_iff (euclidean_isLp 3 3)]
  intro P i r
  change Fin 3 at i
  fin_cases i
  · simpa [medianMechanism] using sqDist_rotMed_le (P (0 : Fin 3)) r _ _
  · simpa [medianMechanism] using sqDist_rotMed_le' _ (P (1 : Fin 3)) r _
  · simpa [medianMechanism] using sqDist_rotMed_le'' _ _ (P (2 : Fin 3)) r

theorem medianMechanism_paretoEfficient : (euclidean 3 3).ParetoEfficient medianMechanism := by
  rw [paretoEfficient_iff (euclidean_isLp 3 3)]
  rintro P ⟨q, hq, i, hi⟩
  have h : q = medianMechanism P := eq_rotMed (hq (0 : Fin 3)) (hq (1 : Fin 3)) (hq (2 : Fin 3))
  rw [h] at hi
  exact lt_irrefl _ hi

theorem third_unit (j : Fin 3) : third (unitDivision j) = if (2 : Fin 3) = j then 1 else 0 := rfl

theorem gap_unit (j : Fin 3) : gap (unitDivision j) =
    (if (0 : Fin 3) = j then 1 else 0) - (if (1 : Fin 3) = j then 1 else 0) := rfl

/-- The joint misreport `(3/4, 0, 1/4)`. -/
def misreport : Division 3 :=
  ofCoords (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)

theorem third_misreport : third misreport = 1 / 4 := rfl

theorem gap_misreport : gap misreport = 3 / 4 := by
  change (1 - 1 / 4 + 3 / 4) / 2 - (1 - 1 / 4 - 3 / 4) / 2 = (3 / 4 : ℝ)
  norm_num

theorem rotMed_unit_coords :
    third (rotMed (unitDivision 0) (unitDivision 1) (unitDivision 2)) = 0 ∧
      gap (rotMed (unitDivision 0) (unitDivision 1) (unitDivision 2)) = 0 := by
  rw [third_rotMed, gap_rotMed]
  simp [third_unit, gap_unit, med]

theorem rotMed_unit_coords' :
    third (rotMed (unitDivision 0) (unitDivision 2) (unitDivision 1)) = 0 ∧
      gap (rotMed (unitDivision 0) (unitDivision 2) (unitDivision 1)) = 0 := by
  rw [third_rotMed, gap_rotMed]
  simp [third_unit, gap_unit, med]

/-- A division with the coordinates `(0, 0)` is no unit division. -/
theorem ne_unitDivision {p : Division 3} (hs : third p = 0) (ht : gap p = 0) (j : Fin 3) :
    p ≠ unitDivision j := by
  rintro rfl
  rw [third_unit] at hs
  rw [gap_unit] at ht
  fin_cases j <;> simp at hs ht

/-- A division with the coordinates `(0, 0)` is worse than `misreport` for `e_0` and `e_2`. -/
theorem sqDist_misreport_lt {p : Division 3} (hs : third p = 0) (ht : gap p = 0) :
    sqDist (unitDivision 0) misreport < sqDist (unitDivision 0) p ∧
      sqDist (unitDivision 2) misreport < sqDist (unitDivision 2) p := by
  simp only [sqDist_three, hs, ht, third_misreport, gap_misreport, third_unit, gap_unit]
  constructor <;> norm_num [Fin.ext_iff]

/-- The profile `(e_0, e_1, e_2)`. -/
def unitProfile : (euclidean 3 3).Profile := fun i => unitDivision i

theorem singleVoterDeviations : Stmt_singleVoterDeviations := by
  obtain ⟨hs, ht⟩ := rotMed_unit_coords
  refine ⟨medianMechanism, ⟨medianMechanism_strategyProof, medianMechanism_paretoEfficient, ?_⟩, ?_⟩
  · rintro ⟨D, hD⟩
    exact ne_unitDivision hs ht D (hD unitProfile)
  · intro h
    obtain ⟨i, hi, hle⟩ := h unitProfile {(0 : Fin 3), (2 : Fin 3)} (fun _ => misreport) ⟨_,
      Finset.mem_insert_self _ _⟩
    have hout : medianMechanism ((euclidean 3 3).jointReport unitProfile {(0 : Fin 3), (2 : Fin 3)}
        fun _ => misreport) = misreport := by
      have h1 : medianMechanism ((euclidean 3 3).jointReport unitProfile
          {(0 : Fin 3), (2 : Fin 3)} fun _ => misreport) =
          rotMed misreport (unitDivision 1) misreport := by
        simp [medianMechanism, jointReport, unitProfile]
      rw [h1, rotMed_rotate, rotMed_rotate, rotMed_self_left]
    rw [hout, disutility_le_iff (euclidean_isLp 3 3)] at hle
    have hlt := sqDist_misreport_lt hs ht
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact absurd hle (not_le.mpr hlt.1)
    · obtain rfl := Finset.mem_singleton.mp hi
      exact absurd hle (not_le.mpr hlt.2)

/-- The rotated median of two reports and `e_1`. -/
def fixedMedian : (euclidean 2 3).Mechanism :=
  fun P => rotMed (P (0 : Fin 2)) (P (1 : Fin 2)) (unitDivision 1)

theorem efficiencyNotUnanimity : Stmt_efficiencyNotUnanimity := by
  obtain ⟨hs, ht⟩ := rotMed_unit_coords'
  let P : (euclidean 2 3).Profile := ![unitDivision 0, unitDivision 2]
  refine ⟨fixedMedian, ?_, fun p => rotMed_self_left p _, ?_, ?_⟩
  · rw [strategyProof_iff (euclidean_isLp 2 3)]
    intro P i r
    change Fin 2 at i
    fin_cases i
    · simpa [fixedMedian] using sqDist_rotMed_le (P (0 : Fin 2)) r _ _
    · simpa [fixedMedian] using sqDist_rotMed_le' _ (P (1 : Fin 2)) r _
  · rintro ⟨D, hD⟩
    change Fin 2 at D
    have h := hD P
    fin_cases D
    · exact ne_unitDivision hs ht 0 h
    · exact ne_unitDivision hs ht 2 h
  · rintro ⟨-, hP, -⟩
    rw [paretoEfficient_iff (euclidean_isLp 2 3)] at hP
    have hlt := sqDist_misreport_lt hs ht
    refine hP P ⟨misreport, fun i => ?_, (0 : Fin 2), hlt.1⟩
    change Fin 2 at i
    fin_cases i
    · exact hlt.1.le
    · exact hlt.2.le

/-! ## The mechanism `lowerReport` -/

theorem sqDist_two (p q : Division 2) : sqDist p q = 2 * (p.share 0 - q.share 0) ^ 2 := by
  have hp := p.sum_share
  have hq := q.sum_share
  rw [Fin.sum_univ_two] at hp hq
  rw [sqDist, Fin.sum_univ_two, show p.share 1 = 1 - p.share 0 by linarith,
    show q.share 1 = 1 - q.share 0 by linarith]
  ring

theorem lowerReport_share (P : (euclidean 3 2).Profile) :
    (lowerReport P).share 0 = min ((P (0 : Fin 3)).share 0) ((P (1 : Fin 3)).share 0) := by
  unfold lowerReport
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (not_le.mp h).le).symm

theorem lowerReport_report (P : (euclidean 3 2).Profile) : ∃ D, lowerReport P = P D := by
  unfold lowerReport
  split_ifs
  · exact ⟨(0 : Fin 3), rfl⟩
  · exact ⟨(1 : Fin 3), rfl⟩

/-- Replacing the first number does not move the minimum closer to it. -/
theorem sq_min_le (a a' b : ℝ) : (a - min a b) ^ 2 ≤ (a - min a' b) ^ 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _
  · rw [min_eq_right h]
    have h1 : min a' b ≤ b := min_le_right _ _
    nlinarith

theorem lowerReport_strategyProof : (euclidean 3 2).StrategyProof lowerReport := by
  rw [strategyProof_iff (euclidean_isLp 3 2)]
  intro P i r
  rw [sqDist_two, sqDist_two, lowerReport_share, lowerReport_share]
  change Fin 3 at i
  fin_cases i
  · simpa using sq_min_le ((P (0 : Fin 3)).share 0) (r.share 0) ((P (1 : Fin 3)).share 0)
  · have h := sq_min_le ((P (1 : Fin 3)).share 0) (r.share 0) ((P (0 : Fin 3)).share 0)
    rw [min_comm, min_comm (r.share 0)] at h
    simpa using h
  · simp

theorem lowerReport_isCounterexample : IsCounterexample (euclidean 3 2) lowerReport := by
  refine ⟨lowerReport_strategyProof,
    paretoEfficient_of_report (euclidean_valid three_pos two_pos) lowerReport_report, ?_⟩
  rintro ⟨D, hD⟩
  change Fin 3 at D
  have key : ∀ P : (euclidean 3 2).Profile,
      min ((P (0 : Fin 3)).share 0) ((P (1 : Fin 3)).share 0) = (P D).share 0 := fun P => by
    rw [← hD P, lowerReport_share]
  let e : Fin 2 → Division 2 := unitDivision
  have h0 := key ![e 0, e 1, e 0]
  have h1 := key ![e 1, e 0, e 0]
  fin_cases D <;> simp [e, unitDivision] at h0 h1

theorem oneDictator : Stmt_oneDictator := by
  refine ⟨lowerReport_isCounterexample, lowerReport_report, fun P h => ?_⟩
  unfold lowerReport
  split_ifs
  · rfl
  · exact h.symm

theorem onlyDictatorship : Stmt_onlyDictatorship := by
  have hD : (euclidean 3 4).Dictatorship (fun P => P 0) := ⟨0, fun _ => rfl⟩
  have hV : (euclidean 3 4).Valid := witness.1
  let e : Fin 2 → Division 2 := unitDivision
  let P : (euclidean 3 2).Profile := ![e 1, e 0, e 0]
  have hP : (lowerReport P).share 0 = 0 := by
    rw [lowerReport_share]
    simp [P, e, unitDivision]
  refine ⟨⟨hD.weaklyGroupStrategyProof.strategyProof, hD.paretoEfficient hV, fun h => h.2.2 hD⟩,
    lowerReport_isCounterexample, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun p : Division 2 => p.share 0)
      (h P (Equiv.swap (0 : Fin 3) (2 : Fin 3)))
    change (lowerReport _).share 0 = (lowerReport P).share 0 at h1
    rw [hP, lowerReport_share] at h1
    have h2 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    simp [P, e, unitDivision, h2] at h1
  · have h1 := h P (fun i => ?_) (0 : Fin 2) ?_
    · exact absurd hP h1.ne'
    · change Fin 3 at i
      fin_cases i
      · exact ⟨(1 : Fin 2), rfl⟩
      · exact ⟨(0 : Fin 2), rfl⟩
      · exact ⟨(0 : Fin 2), rfl⟩
    · change 0 < ∑ i : Fin 3, (P i).share 0
      rw [Fin.sum_univ_three]
      simp [P, e, unitDivision]

end LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration
