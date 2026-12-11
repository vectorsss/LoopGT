module

public import LoopGT.Domains.BudgetAggregation.Challenges.EveryNormProportional.Calibration.Mechanisms
public import LoopGT.Domains.BudgetAggregation.Challenges.EveryNormProportional.Calibration.Taxicab
public import LoopGT.Domains.BudgetAggregation.Proofs

/-!
# Calibration of `every_norm_proportional`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`, which also says what the targets test and
gives the sources cited here.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.EveryNormProportional.Calibration

open LoopGT.BudgetAggregation Environment

theorem witness : Stmt_witness :=
  ⟨taxicab_valid three_pos three_pos, le_refl 3, le_refl 3⟩

theorem range : Stmt_range :=
  ⟨fun _ _ => And.comm,
    ⟨skew_valid two_pos, boxMedian, boxMedian_isCounterexample⟩,
    taxicab_valid three_pos two_pos, uniformMedian, uniformMedian_isCounterexample⟩

/-- In the `ℓ_p` norm all distances of two unit divisions are the same. -/
theorem skew_not_isLp (p : ℝ) : ¬ (skew 3).IsLp p := by
  intro h
  have h1 : (skew 3).disutility (unitDivision 0) (unitDivision 1) =
      (skew 3).disutility (unitDivision 0) (unitDivision 2) := by
    rw [disutility, disutility, h, h]
    congr 1
    change
      ∑ j : Fin 3, |(unitDivision (0 : Fin 3)).share j - (unitDivision (1 : Fin 3)).share j| ^ p =
        ∑ j : Fin 3, |(unitDivision (0 : Fin 3)).share j - (unitDivision (2 : Fin 3)).share j| ^ p
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [unitDivision]
    ring
  rw [skew_disutility, skew_disutility] at h1
  norm_num [unitDivision] at h1

theorem skew_not_strictlyConvex : ¬ (skew 3).StrictlyConvex := by
  intro h
  have hlt := h ((unitDivision (0 : Fin 3)).diff (unitDivision 2))
    ((unitDivision (1 : Fin 3)).diff (unitDivision 2))
    (by
      change (skew 3).disutility (unitDivision 0) (unitDivision 2) = 1
      rw [skew_disutility]
      norm_num [unitDivision])
    (by
      change (skew 3).disutility (unitDivision 1) (unitDivision 2) = 1
      rw [skew_disutility]
      norm_num [unitDivision])
    (fun he => by
      have h0 := congrFun (congrArg Subtype.val he) (0 : Fin 3)
      norm_num [Division.diff, unitDivision] at h0)
  change |(1 / 2 : ℝ) * (((unitDivision (0 : Fin 3)).share 0 - (unitDivision (2 : Fin 3)).share 0) +
      ((unitDivision (1 : Fin 3)).share 0 - (unitDivision (2 : Fin 3)).share 0))| +
    |(1 / 2 : ℝ) * (((unitDivision (0 : Fin 3)).share 1 - (unitDivision (2 : Fin 3)).share 1) +
      ((unitDivision (1 : Fin 3)).share 1 - (unitDivision (2 : Fin 3)).share 1))| < 1 at hlt
  norm_num [unitDivision] at hlt

theorem everyNorm : Stmt_everyNorm := by
  refine ⟨skew_valid three_pos, ⟨le_refl 3, le_refl 3⟩, skew_not_strictlyConvex, skew_not_isLp,
    ?_, ?_⟩ <;>
    rw [skew_disutility] <;>
    norm_num [unitDivision]

theorem normNotSeminorm : Stmt_normNotSeminorm := by
  refine ⟨⟨le_refl 3, le_refl 3⟩, ⟨meanOr fun _ => unitDivision 0, meanOr_isCounterexample _⟩,
    fun h => ?_, fun h => ?_⟩
  · have h0 : (unitDivision (0 : Fin 3)) = unitDivision 1 :=
      Valid.eq_of_disutility_eq_zero h (rfl : degenerate.disutility _ _ = 0)
    have h1 := congrFun (congrArg Division.share h0) 0
    norm_num [unitDivision] at h1
  · by_contra hE
    exact h ⟨⟨taxicab 3 3, witness⟩, fun E hV hC A hA => hE ⟨E, hV, hC, A, hA⟩⟩

theorem oneEnvironment : Stmt_oneEnvironment :=
  fun h => h.2

/-! ## The question written out -/

/-- A norm on the differences of divisions, as a seminorm of Mathlib. -/
def seminormOf {m : ℕ} (N : (Fin m → ℝ) → ℝ) (hN : IsNormOnDifferences N) :
    Seminorm ℝ (diffSpace m) :=
  Seminorm.of (fun v => N v.1)
    (fun v w => hN.1 _ _ (sum_eq_zero_of_mem_diffSpace v.2) (sum_eq_zero_of_mem_diffSpace w.2))
    (fun a v => hN.2.1 a _ (sum_eq_zero_of_mem_diffSpace v.2))

/-- The single-minded profiles are the profiles of unit divisions. -/
theorem proportional_iff {E : Environment} (A : E.Mechanism) :
    E.Proportional A ↔ ∀ (c : Fin E.numVoters → Fin E.numProjects) (j : Fin E.numProjects),
      (A fun i => unitDivision (c i)).share j =
        ((Finset.univ.filter fun i => c i = j).card : ℝ) / (E.numVoters : ℝ) := by
  have key : ∀ (c : Fin E.numVoters → Fin E.numProjects) (j : Fin E.numProjects),
      1 / (E.numVoters : ℝ) * ∑ i, (unitDivision (c i)).share j =
        ((Finset.univ.filter fun i => c i = j).card : ℝ) / (E.numVoters : ℝ) := by
    intro c j
    have h : ∑ i, (unitDivision (c i)).share j =
        ((Finset.univ.filter fun i => c i = j).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [unitDivision, eq_comm]
    rw [h, one_div, inv_mul_eq_div]
  constructor
  · intro h c j
    rw [← key]
    exact h _ (fun i => ⟨c i, rfl⟩) j
  · intro h P hP j
    choose c hc using hP
    obtain rfl : P = fun i => unitDivision (c i) := funext hc
    rw [h, key]

open Classical in
/-- The norm of an environment, continued by `0` to all vectors. -/
def extend (E : Environment) (v : Fin E.numProjects → ℝ) : ℝ :=
  if h : v ∈ diffSpace E.numProjects then E.norm ⟨v, h⟩ else 0

theorem extend_apply (E : Environment) (v : diffSpace E.numProjects) :
    extend E v.1 = E.norm v := by
  rw [extend, dite_eq_left v.2]

theorem extend_diff (E : Environment) (p q : Division E.numProjects) :
    extend E (p.share - q.share) = E.disutility p q :=
  extend_apply E (p.diff q)

theorem extend_isNorm {E : Environment} (hE : E.Valid) : IsNormOnDifferences (extend E) := by
  have mem : ∀ {v : Fin E.numProjects → ℝ}, ∑ j, v j = 0 → v ∈ diffSpace E.numProjects :=
    fun h => mem_diffSpace_of_sum_eq_zero hE.numProjects_pos h
  refine ⟨fun v w hv hw => ?_, fun a v hv => ?_, fun v hv h => ?_⟩
  · have h1 := extend_apply E ⟨v, mem hv⟩
    have h2 := extend_apply E ⟨w, mem hw⟩
    have h3 := extend_apply E (⟨v, mem hv⟩ + ⟨w, mem hw⟩)
    simp only [Submodule.coe_add] at h1 h2 h3
    rw [h1, h2, h3]
    exact map_add_le_add _ _ _
  · have h1 := extend_apply E ⟨v, mem hv⟩
    have h2 := extend_apply E (a • ⟨v, mem hv⟩)
    simp only [Submodule.coe_smul] at h1 h2
    rw [h1, h2, map_smul_eq_mul, Real.norm_eq_abs]
  · have h1 := extend_apply E ⟨v, mem hv⟩
    simp only at h1
    rw [h1] at h
    exact congrArg Subtype.val (hE.norm_definite _ h)

/-- A counterexample of a valid environment, written out. -/
theorem IsCounterexample.written_out {E : Environment} {A : E.Mechanism}
    (hA : IsCounterexample E A) :
    (∀ (P : E.Profile) (i : Fin E.numVoters) (r : Division E.numProjects),
      extend E ((P i).share - (A P).share) ≤
        extend E ((P i).share - (A (Function.update P i r)).share)) ∧
    (∀ P : E.Profile, ¬ ∃ q : Division E.numProjects,
      (∀ i, extend E ((P i).share - q.share) ≤ extend E ((P i).share - (A P).share)) ∧
        ∃ i, extend E ((P i).share - q.share) < extend E ((P i).share - (A P).share)) ∧
    ∀ (c : Fin E.numVoters → Fin E.numProjects) (j : Fin E.numProjects),
      (A fun i => unitDivision (c i)).share j =
        ((Finset.univ.filter fun i => c i = j).card : ℝ) / (E.numVoters : ℝ) := by
  simp only [extend_diff]
  exact ⟨hA.1, hA.2.1, (proportional_iff A).mp hA.2.2⟩

theorem everyEnvironment : Stmt_everyEnvironment := by
  constructor
  · rintro ⟨_, h⟩ n m hn hm N hN ⟨A, hSP, hPE, hPr⟩
    let E : Environment := ⟨n, m, seminormOf N hN⟩
    have hV : E.Valid := by
      refine ⟨by change 0 < n; omega, by change 0 < m; omega, fun v hv => Subtype.ext ?_⟩
      exact hN.2.2 _ (sum_eq_zero_of_mem_diffSpace v.2) hv
    exact h E hV ⟨hm, hn⟩ A ⟨hSP, hPE, (proportional_iff (E := E) A).mpr hPr⟩
  · exact fun h => ⟨⟨taxicab 3 3, witness⟩, fun E hV hE A hA =>
      h _ _ hE.2 hE.1 (extend E) (extend_isNorm hV) ⟨A, IsCounterexample.written_out hA⟩⟩

/-! ## The properties of a counterexample -/

theorem exactProportions : Stmt_exactProportions := by
  refine ⟨⟨phantom (1 / 3), phantom_strategyProof _, phantom_paretoEfficient _,
      phantom_third_signProportional, phantom_third_positiveShare,
      phantom_third_not_isCounterexample⟩,
    phantom (1 / 2), phantom_half_isCounterexample,
    ![unitDivision 1, ofShare (1 / 2) (by norm_num) (by norm_num)], 0, ?_⟩
  rw [phantom_share, Fin.sum_univ_two]
  norm_num [unitDivision, ofShare, med]

/-- The division `(0, 1/2, 1/2)`. -/
def half : Division 3 := ofShares 0 (1 / 2) le_rfl (by norm_num) (by norm_num)

theorem half_zero : half.share 0 = 0 := rfl

theorem half_one : half.share 1 = 1 / 2 := rfl

/-- A profile at which some voter reports `half` is not single-minded. -/
theorem not_singleMinded_of_half {P : Fin 3 → Division 3} (i : Fin 3) (h : P i = half) :
    ¬ degenerate.SingleMinded P :=
  not_singleMinded i 1 (by rw [h, half_one]; norm_num) (by rw [h, half_one]; norm_num)

theorem paretoEfficiency : Stmt_paretoEfficiency := by
  refine ⟨⟨uniformBox, uniformBox_strategyProof, uniformBox_proportional, uniformBox_unanimous,
      uniformBox_weaklyEfficient, fun h => uniformBox_not_paretoEfficient h.2.1⟩,
    meanOr fun _ => unitDivision 0, meanOr_isCounterexample _, fun h => ?_, fun h => ?_⟩
  · have h0 := h half
    rw [meanOr_apply _ (not_singleMinded_of_half 0 rfl)] at h0
    have h1 := congrFun (congrArg Division.share h0) (0 : Fin 3)
    norm_num [unitDivision, half_zero] at h1
  · obtain ⟨-, i, hi⟩ := h (fun _ => half) (0 : Fin 3)
    rw [meanOr_apply _ (not_singleMinded_of_half 0 rfl)] at hi
    norm_num [unitDivision, half_zero] at hi

open Classical in
/-- `e_0` if the voter `0` gives at least half to the project `0`, and `e_1` otherwise. -/
def zeroOrOne : degenerate.Mechanism := fun P : Fin 3 → Division 3 =>
  if 1 / 2 ≤ (P 0).share 0 then unitDivision 0 else unitDivision 1

theorem zeroOrOne_zero {P : Fin 3 → Division 3} (h : 1 / 2 ≤ (P 0).share 0) :
    zeroOrOne P = unitDivision 0 :=
  ite_eq_left h

theorem zeroOrOne_one {P : Fin 3 → Division 3} (h : (P 0).share 0 = 0) :
    zeroOrOne P = unitDivision 1 :=
  ite_eq_right (by rw [h]; norm_num)

theorem meanOr_zeroOrOne_not_anonymous : ¬ degenerate.Anonymous (meanOr zeroOrOne) := by
  intro h
  have h0 := h ![unitDivision 0, half, half] (Equiv.swap (0 : Fin 3) 1)
  rw [meanOr_apply _ (not_singleMinded_of_half 0 rfl),
    meanOr_apply _ (not_singleMinded_of_half 1 rfl), zeroOrOne_one half_zero,
    zeroOrOne_zero (by change (1 : ℝ) / 2 ≤ (unitDivision (0 : Fin 3)).share 0
                       norm_num [unitDivision])] at h0
  have h1 := congrFun (congrArg Division.share h0) (0 : Fin 3)
  norm_num [unitDivision] at h1

theorem meanOr_zeroOrOne_not_neutral : ¬ Neutral degenerate (meanOr zeroOrOne) := by
  intro h
  let half' : Division 3 := ofShares (1 / 2) 0 (by norm_num) le_rfl (by norm_num)
  have h0 := h (Equiv.swap (0 : Fin 3) 1) ![unitDivision 2, half, half]
    ![unitDivision 2, half', half']
    (by
      intro i j
      change Fin 3 at i j
      have u : ∀ j : Fin 3, (unitDivision (2 : Fin 3)).share j =
          (unitDivision (2 : Fin 3)).share (Equiv.swap (0 : Fin 3) 1 j) := by
        intro j
        fin_cases j <;> norm_num [unitDivision, Equiv.swap_apply_def]
      have v : ∀ j : Fin 3, half'.share j = half.share (Equiv.swap (0 : Fin 3) 1 j) := by
        intro j
        fin_cases j <;> norm_num [half', half, ofShares, Equiv.swap_apply_def]
      fin_cases i
      · exact u j
      · exact v j
      · exact v j) (1 : Fin 3)
  have hQ : ¬ degenerate.SingleMinded ![unitDivision 2, half', half'] :=
    not_singleMinded 1 0 (by change (1 : ℝ) / 2 ≠ 0; norm_num)
      (by change (1 : ℝ) / 2 ≠ 1; norm_num)
  rw [meanOr_apply _ hQ, meanOr_apply _ (not_singleMinded_of_half 1 rfl), zeroOrOne_one rfl,
    zeroOrOne_one rfl] at h0
  norm_num [unitDivision] at h0

theorem meanOr_zeroOrOne_not_continuous :
    ¬ ContinuousInShares degenerate (meanOr zeroOrOne) := by
  intro h
  let P : Fin 3 → Division 3 := ![unitDivision 0, unitDivision 1, unitDivision 1]
  have hP : degenerate.SingleMinded P := by
    intro i
    change Fin 3 at i
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨δ, hδ, hQ⟩ := h P (1 / 3) (by norm_num)
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have ht2 : t ≤ 1 / 2 := min_le_right _ _
  let p : Division 3 := ofShares (1 - t) t (by linarith) ht.le (by linarith)
  let Q : Fin 3 → Division 3 := ![p, unitDivision 1, unitDivision 1]
  have h0 := hQ Q (by
    intro i j
    change Fin 3 at i j
    fin_cases i
    · change |p.share j - (unitDivision (0 : Fin 3)).share j| < δ
      fin_cases j
      · change |1 - t - 1| < δ
        rw [abs_of_nonpos (by linarith)]
        linarith
      · change |t - 0| < δ
        rw [abs_of_nonneg (by linarith)]
        linarith
      · change |1 - (1 - t) - t - 0| < δ
        rw [show 1 - (1 - t) - t - 0 = 0 by ring, abs_zero]
        exact hδ
    · change |(unitDivision (1 : Fin 3)).share j - (unitDivision (1 : Fin 3)).share j| < δ
      rw [sub_self, abs_zero]
      exact hδ
    · change |(unitDivision (1 : Fin 3)).share j - (unitDivision (1 : Fin 3)).share j| < δ
      rw [sub_self, abs_zero]
      exact hδ) (0 : Fin 3)
  have hQ' : ¬ degenerate.SingleMinded Q :=
    not_singleMinded 0 1 (show t ≠ 0 from ht.ne') (show t ≠ 1 by linarith)
  rw [meanOr_singleMinded _ hP, meanOr_apply _ hQ',
    zeroOrOne_zero (show 1 / 2 ≤ 1 - t by linarith)] at h0
  change |(unitDivision (0 : Fin 3)).share 0 - 1 / 3 * ∑ i : Fin 3, (P i).share 0| < 1 / 3 at h0
  rw [Fin.sum_univ_three] at h0
  change |(unitDivision (0 : Fin 3)).share 0 - 1 / 3 * ((unitDivision (0 : Fin 3)).share 0 +
    (unitDivision (1 : Fin 3)).share 0 + (unitDivision (1 : Fin 3)).share 0)| < 1 / 3 at h0
  norm_num [unitDivision, abs_of_nonneg] at h0

theorem anyFunction : Stmt_anyFunction :=
  ⟨meanOr zeroOrOne, meanOr_isCounterexample _, meanOr_zeroOrOne_not_anonymous,
    meanOr_zeroOrOne_not_neutral, meanOr_zeroOrOne_not_continuous⟩

theorem singleDeviations : Stmt_singleDeviations := fun _ _ => Iff.rfl

/-! ## Known cases -/

theorem strictlyConvexNorms : Stmt_strictlyConvexNorms :=
  ⟨⟨lpEnvironment 3 3 2 one_le_two, lpEnvironment_valid three_pos three_pos one_le_two,
    ⟨le_refl 3, le_refl 3⟩, (lpEnvironment_isLp 3 3 one_le_two).strictlyConvex one_lt_two⟩,
    fun _ hV ⟨⟨hm, hn⟩, hE⟩ _ ⟨hSP, hPE, hPr⟩ =>
      hSP.not_signProportional hV hE hPE hm (by omega) (hPr.signProportional hV)⟩

theorem taxicabThree : Stmt_taxicabThree := taxicab_three

end LoopGT.BudgetAggregation.Challenges.EveryNormProportional.Calibration
