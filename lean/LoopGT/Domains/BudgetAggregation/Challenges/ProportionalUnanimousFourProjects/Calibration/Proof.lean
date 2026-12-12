module

public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration
public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration.Taxicab

/-!
# Calibration of `proportional_unanimous_four_projects`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`. Helper lemmas are in
`Calibration/Basic.lean` (distances and norms), `Calibration/Mechanisms.lean` (the mechanisms for
the `ℓ_2` norm and for `box`) and `Calibration/Taxicab.lean` (independent markets for the `ℓ_1`
norm).
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration

open LoopGT.BudgetAggregation Environment

/-! ## The classes of the two parts -/

theorem euclidean_partOneClass {n : ℕ} (he : Even n) (hn : 2 ≤ n) :
    partOneClass (euclidean n 3) :=
  ⟨euclidean_isLp n 3, rfl, he, hn⟩

theorem euclidean_partTwoClass (n : ℕ) : partTwoClass (euclidean n 4) :=
  ⟨rfl, projectSymmetric_of_isLp (euclidean_isLp n 4)⟩

theorem maxNorm_partTwoClass (n : ℕ) : partTwoClass (maxNorm n 4) :=
  ⟨rfl, maxNorm_projectSymmetric n 4⟩

theorem witness : Stmt_witness :=
  ⟨euclidean_valid (by norm_num) (by norm_num), euclidean_partOneClass ⟨1, rfl⟩ le_rfl,
    maxNorm_valid one_pos (by norm_num), maxNorm_partTwoClass 1⟩

theorem partOneRange : Stmt_partOneRange :=
  ⟨fun _ _ => ⟨fun ⟨_, hm, he, hn⟩ => ⟨he, hn, hm⟩, fun ⟨he, hn, hm⟩ =>
      ⟨euclidean_isLp _ _, hm, he, hn⟩⟩,
    euclidean_valid (by norm_num) (by norm_num)⟩

theorem symmetricNorm : Stmt_symmetricNorm :=
  ⟨maxNorm_valid one_pos (by norm_num), maxNorm_partTwoClass 1,
    fun ⟨_, hp, h⟩ => maxNorm_not_isLp hp h, maxNorm_not_strictlyConvex 1,
    fun k => ⟨weightedMax_valid one_pos k, fun h => weightedMax_not_projectSymmetric 1 k h.2,
      fun σ v w hσ h => weightedMax_perm 1 k σ v w hσ h⟩⟩

theorem partTwoRange : Stmt_partTwoRange := fun n m =>
  ⟨⟨fun h => h.1, fun h => ⟨h, maxNorm_projectSymmetric n m⟩⟩,
    ⟨fun h => h.1, fun h => ⟨h, projectSymmetric_of_isLp (euclidean_isLp n m)⟩⟩⟩

theorem nonVacuous : Stmt_nonVacuous := by
  refine ⟨fun E _ hE p q => disutility_eq_sqrt hE.1 p q, ?_,
    euclidean_valid (by norm_num) (by norm_num), euclidean_partTwoClass 2⟩
  rw [disutility_unitDivision (euclidean_isLp 2 3) two_pos (by decide), Real.sqrt_eq_rpow]

/-! ## The properties of the mechanisms -/

theorem maxNorm_proportional_share {A : (maxNorm 2 4).Mechanism}
    (hA : (maxNorm 2 4).Proportional A) (j : Fin 4) :
    (A (unitPair 0 1)).share j =
      1 / 2 * ((unitDivision (0 : Fin 4)).share j + (unitDivision (1 : Fin 4)).share j) := by
  have h := hA (unitPair 0 1) (fun i => ?_) j
  · rw [h]
    change 1 / ((2 : ℕ) : ℝ) * ∑ i : Fin 2, (unitPair 0 1 i).share j = _
    rw [Fin.sum_univ_two]
    norm_num [unitPair]
  · change Fin 2 at i
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem exactProportions : Stmt_exactProportions := by
  refine ⟨fun A ⟨⟨_, _, hP⟩, _⟩ => ?_, ⟨rotatedMedian, rotatedMedian_strategyProof,
    rotatedMedian_unanimous, rotatedMedian_anonymous, rotatedMedian_signProportional,
    fun h => rotatedMedian_not_proportional h.2.2⟩,
    ⟨phantom, ⟨phantom_isProportionalRule, phantom_anonymous⟩, phantom_not_mean⟩⟩
  rw [maxNorm_proportional_share hP, maxNorm_proportional_share hP]
  simp [unitDivision]

theorem anonymityPlace : Stmt_anonymityPlace :=
  ⟨fun _ _ h => h.2, box_valid, ⟨changedMedian, changedMedian_isProportionalRule,
    changedMedian_not_anonymous⟩, fun h A hA =>
      h.1.2 (euclidean 2 3) (euclidean_valid (by norm_num) (by norm_num))
        (euclidean_partOneClass ⟨1, rfl⟩ le_rfl) A hA⟩

/-- In an environment with one voter, her report has part 2's property. -/
theorem oneVoter : Stmt_oneVoter := by
  intro E hE h1
  have h0 : 0 < E.numVoters := hE.numVoters_pos
  let i₀ : Fin E.numVoters := ⟨0, h0⟩
  have hi : ∀ i : Fin E.numVoters, i = i₀ := fun i => Fin.ext (by have := i.2; omega)
  have hD : E.Dictatorship (fun P => P i₀) := ⟨i₀, fun _ => rfl⟩
  refine ⟨fun P => P i₀, ⟨hD.weaklyGroupStrategyProof.strategyProof, hD.unanimous,
    fun P _ j => ?_⟩, fun P σ => ?_⟩
  · rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _) fun i _ hne => absurd (hi i) hne, h1]
    simp
  · change P (σ i₀) = P i₀
    rw [hi (σ i₀)]

/-! ## The whole statement -/

theorem everyEvenNumber : Stmt_everyEvenNumber := fun h A hA =>
  h.1.2 (euclidean 4 3) (euclidean_valid (by norm_num) (by norm_num))
    (euclidean_partOneClass ⟨2, rfl⟩ (by norm_num)) A hA

theorem everySymmetricNorm : Stmt_everySymmetricNorm := by
  intro h
  obtain ⟨A, ⟨hS, hU, hP⟩, hA⟩ := h.2.2 (maxNorm 3 4) (maxNorm_valid (by norm_num) (by norm_num))
    (maxNorm_partTwoClass 3)
  obtain ⟨A', ⟨hS', hU', hP'⟩, hA'⟩ := h.2.2 (euclidean 3 4)
    (euclidean_valid (by norm_num) (by norm_num)) (euclidean_partTwoClass 3)
  exact ⟨⟨A, hS, hU, hA, hP⟩, A', hS', hU', hA', hP'⟩

theorem exists_partOneClass : LoopGT.Witness family partOneClass :=
  ⟨_, witness.1, witness.2.1⟩

theorem exists_partTwoClass : LoopGT.Witness family partTwoClass :=
  ⟨_, witness.2.2.1, witness.2.2.2⟩

theorem bothParts : Stmt_bothParts := by
  constructor
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
    refine ⟨fun n he hn ⟨A, hA, hU, hP⟩ => ?_, fun n N hn hN hσ => ?_⟩
    · exact h1 (euclidean n 3) (euclidean_valid (by omega) (by norm_num))
        (euclidean_partOneClass he hn) A
        ⟨(strategyProof_iff (euclidean_isLp n 3) A).mpr hA, hU,
          (proportional_iff (E := euclidean n 3) A).mpr hP⟩
    · let E : Environment := ⟨n, 4, N⟩
      obtain ⟨A, ⟨hS, hU, hP⟩, hA⟩ := h2 E ⟨hn, by norm_num, hN⟩ ⟨rfl, hσ⟩
      exact ⟨A, hS, hU, hA, (proportional_iff (E := E) A).mp hP⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨exists_partOneClass, fun E _ hE A ⟨hA, hU, hP⟩ => ?_⟩,
      ⟨exists_partTwoClass, fun E hV hE => ?_⟩⟩
    · obtain ⟨n, m, N⟩ := E
      obtain ⟨h2', hm, he, hn⟩ := hE
      change m = 3 at hm
      subst hm
      exact h1 n he hn ⟨A, (strategyProof_iff h2' A).mp hA, hU, (proportional_iff A).mp hP⟩
    · obtain ⟨n, m, N⟩ := E
      obtain ⟨hm, hσ⟩ := hE
      change m = 4 at hm
      subst hm
      obtain ⟨A, hS, hU, hA, hP⟩ := h2 n N hV.numVoters_pos hV.norm_definite hσ
      exact ⟨A, ⟨hS, hU, (proportional_iff (E := ⟨n, 4, N⟩) A).mpr hP⟩, hA⟩

/-! ## Known cases -/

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

theorem taxicabFourProjects : Stmt_taxicabFourProjects :=
  ⟨taxicab_valid two_pos (by norm_num), taxicab_isLp 2 4,
    ⟨rfl, projectSymmetric_of_isLp (taxicab_isLp 2 4)⟩, taxicabPhantom 4,
    ⟨taxicabPhantom_strategyProof 4, taxicabPhantom_unanimous 4, taxicabPhantom_proportional 4⟩,
    taxicabPhantom_anonymous 4⟩

end LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration
