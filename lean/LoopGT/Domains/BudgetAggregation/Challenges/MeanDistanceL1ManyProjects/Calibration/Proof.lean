module

public import LoopGT.Domains.BudgetAggregation.Challenges.MeanDistanceL1ManyProjects.Calibration
public import LoopGT.Domains.BudgetAggregation.Challenges.MeanDistanceL1ManyProjects.Calibration.Basic

/-!
# Calibration of `mean_distance_l1_many_projects`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`. Helper lemmas are in
`Calibration/Basic.lean`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.MeanDistanceL1ManyProjects.Calibration

open LoopGT.BudgetAggregation Environment

/-! ## The environments of the question -/

theorem witness : Stmt_witness :=
  ⟨taxicab_valid two_pos two_pos, taxicab_isLp 2 2⟩

theorem lOneOnly : Stmt_lOneOnly := by
  refine ⟨fun n m hn hm => ⟨taxicab_valid hn hm, taxicab_isLp n m⟩,
    fun E _ hE p q => disutility_eq_lOneDist hE p q,
    ⟨lpEnvironment 2 3 2 one_le_two, lpEnvironment_valid two_pos three_pos _,
      lpEnvironment_isLp 2 3 _, rfl, rfl, fun h => ?_⟩,
    ⟨scaled 4, scaled_valid (by norm_num), scaled_norm_eq (by norm_num), rfl, rfl,
      scaled_not_isLp (by norm_num)⟩,
    ⟨scaled (1 / 4), scaled_valid (by norm_num), scaled_norm_eq (by norm_num), rfl, rfl,
      scaled_not_isLp (by norm_num)⟩⟩
  -- At `e_0 - e_1` the `ℓ_1` norm is `2`, and the `ℓ_2` norm is `√2`.
  have hab : (0 : Fin 3) ≠ 1 := by decide
  have h1 := IsLp.norm_one h ((unitDivision (0 : Fin 3)).diff (unitDivision 1))
  have h2 := lpEnvironment_isLp 2 3 one_le_two ((unitDivision (0 : Fin 3)).diff (unitDivision 1))
  have h3 := h2.symm.trans (h1.trans (sum_abs_unit_diff hab))
  have h4 : ∑ j : Fin 3, |((unitDivision (0 : Fin 3)).diff (unitDivision 1)).1 j| ^ (2 : ℝ) =
      2 := by
    simp [Fin.sum_univ_three, Division.diff, unitDivision]
    norm_num
  have h5 : (∑ j : Fin 3, |((unitDivision (0 : Fin 3)).diff (unitDivision 1)).1 j| ^ (2 : ℝ)) ^
      (1 / 2 : ℝ) = 2 := h3
  rw [h4, ← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_mul_self_eq two_pos.le two_pos.le] at h5
  norm_num at h5

/-! ## The whole statement -/

theorem oneConstant : Stmt_oneConstant := by
  constructor
  · rintro ⟨-, ε, hε, h⟩
    refine ⟨2 - ε, by linarith, fun n m hn hm => ?_⟩
    obtain ⟨A, hA, hd⟩ := not_not.mp (h (taxicab n m) (taxicab_valid hn hm) (taxicab_isLp n m))
    refine ⟨A, fun P i q => ?_, fun P => (distanceToMean_eq (taxicab n m) P (A P)).symm.le.trans
      (hd P)⟩
    have h' := hA P i q
    rwa [disutility_eq_lOneDist (taxicab_isLp n m), disutility_eq_lOneDist (taxicab_isLp n m)] at h'
  · rintro ⟨r, hr, h⟩
    refine ⟨⟨_, witness⟩, 2 - r, by linarith, fun (E : Environment) hE h1 hex => ?_⟩
    obtain ⟨A, hA, hd⟩ := h E.numVoters E.numProjects hE.numVoters_pos hE.numProjects_pos
    refine hex ⟨A, fun P i q => ?_, fun P => ?_⟩
    · rw [disutility_eq_lOneDist h1, disutility_eq_lOneDist h1]
      exact hA P i q
    · rw [distanceToMean_eq, sub_sub_cancel]
      exact hd P

theorem noDegenerate : Stmt_noDegenerate := by
  refine ⟨⟨_, witness⟩,
    ⟨taxicab_isLp 0 0, fun h => absurd h.numVoters_pos (lt_irrefl 0), ?_⟩, ?_⟩
  · rintro r ⟨A, -⟩
    have h := (A (fun i => i.elim0)).sum_share
    simp at h
  · intro E hE _ hex
    exact hex ⟨fun _ => unitDivision ⟨0, hE.numProjects_pos⟩, fun _ _ _ => le_rfl,
      fun P => distanceToMean_le_two hE P _⟩

/-! ## The distance -/

theorem distance_unit :
    distanceToMean (taxicab 2 2) (fun _ => unitDivision 1) (unitDivision 0) = 2 := by
  refine (distanceToMean_two (fun _ => unitDivision 1) (unitDivision 0)).trans ?_
  rw [unit_zero_share, unit_one_share]
  norm_num

theorem not_staysWithin_unit {r : ℝ} (hr : r < 2) :
    ¬ StaysWithin (taxicab 2 2) (fun _ => unitDivision 0) r := by
  rintro ⟨-, h⟩
  exact absurd (distance_unit.symm.le.trans (h _)) (not_le.mpr hr)

theorem fullDistance : Stmt_fullDistance :=
  ⟨distance_unit, fun _ hr => not_staysWithin_unit hr⟩

theorem meanOfReports : Stmt_meanOfReports := by
  refine (distanceToMean_two (fun i => unitDivision i) half).trans ?_
  rw [unit_zero_share, unit_one_share, half_share]
  norm_num

/-! ## The mechanisms -/

theorem oneMechanism : Stmt_oneMechanism :=
  ⟨fun _ hr => exceedsDistance_of_lt hr,
    fun P => ⟨fun _ => mean P, strategyProof_const _, distanceToMean_mean P⟩,
    ⟨phantom, phantom_strategyProof, fun _ hP => phantom_singleMinded hP⟩,
    ⟨mean, distanceToMean_mean⟩⟩

/-- The dictatorship of the voter `0` stays within `1`. -/
theorem dictator_staysWithin : StaysWithin (taxicab 2 2) (fun P => P (0 : Fin 2)) 1 := by
  refine ⟨fun P i r => ?_, fun P => ?_⟩
  · rcases eq_or_ne i (0 : Fin 2) with rfl | hi
    · rw [disutility_self]
      exact disutility_nonneg _ _
    · have h : Function.update P i r (0 : Fin 2) = P (0 : Fin 2) :=
        Function.update_of_ne hi.symm _ _
      exact (congrArg ((taxicab 2 2).disutility (P i)) h).symm.le
  · refine (distanceToMean_two P (P (0 : Fin 2))).trans_le ?_
    have h0 := (P (0 : Fin 2)).share_nonneg (0 : Fin 2)
    have h1 := (P (1 : Fin 2)).share_nonneg (0 : Fin 2)
    have h2 := share_zero_le (P (0 : Fin 2))
    have h3 := share_zero_le (P (1 : Fin 2))
    rw [abs_le]
    constructor <;> linarith

theorem someMechanism : Stmt_someMechanism :=
  ⟨⟨strategyProof_const _, not_staysWithin_unit one_lt_two⟩, dictator_staysWithin,
    fun h => h ⟨_, dictator_staysWithin⟩⟩

theorem nearerUnit_staysWithin : StaysWithin (taxicab 2 2) nearerUnit (3 / 2) := by
  refine ⟨strategyProof_two fun P i r => ?_, fun P => ?_⟩
  · rw [nearerUnit_share, nearerUnit_share]
    fin_cases i
    · have h0 := (P 0).share_nonneg 0
      have h1 := share_zero_le (P 0)
      change |(P 0).share 0 - _| ≤ |(P 0).share 0 - _|
      split_ifs <;> rw [abs_le] <;>
        rcases abs_cases ((P 0).share 0 - 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rcases abs_cases ((P 0).share 0 - 0) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
        constructor <;> linarith
    · simp
  · refine (distanceToMean_two P (nearerUnit P)).trans_le ?_
    rw [nearerUnit_share]
    have h0 := (P (0 : Fin 2)).share_nonneg (0 : Fin 2)
    have h1 := (P (1 : Fin 2)).share_nonneg (0 : Fin 2)
    have h2 := share_zero_le (P (0 : Fin 2))
    have h3 := share_zero_le (P (1 : Fin 2))
    split_ifs with h <;> rw [abs_le] <;> constructor <;> linarith

/-- `nearerUnit` selects `e_0` if both voters report `(1/2, 1/2)`. -/
theorem nearerUnit_half : nearerUnit (fun _ => half) = unitDivision (0 : Fin 2) :=
  ext_two (by rw [nearerUnit_share, half_share, unit_zero_share]; simp)

theorem nearerUnit_units : (nearerUnit fun i => unitDivision i).share (0 : Fin 2) = 1 := by
  rw [nearerUnit_share, unit_zero_share]
  norm_num

theorem nearerUnit_not_unanimous : ¬ (taxicab 2 2).Unanimous nearerUnit := by
  intro h
  have h1 := congrArg (fun q : Division 2 => q.share 0) (nearerUnit_half.symm.trans (h half))
  simp only [unit_zero_share, half_share] at h1
  norm_num at h1

theorem nearerUnit_not_proportional : ¬ (taxicab 2 2).Proportional nearerUnit := by
  intro h
  have h1 : (nearerUnit fun i => unitDivision i).share (0 : Fin 2) =
      1 / ((2 : ℕ) : ℝ) * ∑ i : Fin 2, (unitDivision i).share 0 :=
    h (fun i => unitDivision i) (fun i => ⟨i, rfl⟩) (0 : Fin 2)
  rw [nearerUnit_units, Fin.sum_univ_two, unit_zero_share, unit_one_share] at h1
  norm_num at h1

theorem nearerUnit_not_anonymous : ¬ (taxicab 2 2).Anonymous nearerUnit := by
  intro h
  have h1 := congrArg (fun q : Division 2 => q.share 0)
    (h (fun i => unitDivision i) (Equiv.swap (0 : Fin 2) 1))
  have h2 : (nearerUnit fun i => unitDivision (Equiv.swap (0 : Fin 2) 1 i)).share (0 : Fin 2) =
      0 := by
    rw [nearerUnit_share, Equiv.swap_apply_left, unit_one_share]
    norm_num
  exact zero_ne_one (h2.symm.trans (h1.trans nearerUnit_units))

theorem nearerUnit_not_neutral : ¬ Neutral (taxicab 2 2) nearerUnit := by
  intro h
  have h1 := h (Equiv.swap (0 : Fin 2) 1) (fun _ => half) (fun _ => half) (fun _ _ => rfl)
    (0 : Fin 2)
  rw [nearerUnit_half, Equiv.swap_apply_left] at h1
  simp [unitDivision] at h1

theorem nearerUnit_not_continuous : ¬ ContinuousInShares (taxicab 2 2) nearerUnit := by
  intro h
  obtain ⟨δ, hδ, hQ⟩ := h (fun _ => half) (1 / 2) (by norm_num)
  set t : ℝ := min (δ / 2) (1 / 2) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
  have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have ht2 : t ≤ 1 / 2 := min_le_right _ _
  have hs : (ofShare (1 / 2 - t) (by linarith) (by linarith)).share 0 = 1 / 2 - t := rfl
  have h1 := hQ (fun _ => ofShare (1 / 2 - t) (by linarith) (by linarith)) (fun _ j => by
    have : ∀ j : Fin 2, |(ofShare (1 / 2 - t) (by linarith) (by linarith)).share j -
        half.share j| < δ := by
      intro j
      fin_cases j
      · change |1 / 2 - t - 1 / 2| < δ
        rw [abs_lt]
        constructor <;> linarith
      · change |1 - (1 / 2 - t) - 1 / 2| < δ
        rw [abs_lt]
        constructor <;> linarith
    exact this j) (0 : Fin 2)
  rw [nearerUnit_half, unit_zero_share, nearerUnit_share, hs, ite_eq_right (by linarith)] at h1
  norm_num at h1

theorem onlyStrategyProof : Stmt_onlyStrategyProof :=
  ⟨nearerUnit_staysWithin, nearerUnit_not_proportional, nearerUnit_not_anonymous,
    nearerUnit_not_neutral, nearerUnit_not_continuous, nearerUnit_not_unanimous,
    fun h => nearerUnit_not_unanimous (h.unanimous (taxicab_valid two_pos two_pos))⟩

/-! ## A known case -/

theorem twoProjects : Stmt_twoProjects := by
  refine fun r => ⟨fun h => ?_, exceedsDistance_of_lt⟩
  by_contra hr
  exact h ⟨phantom, phantom_strategyProof, fun P => (phantom_distance P).trans (not_lt.mp hr)⟩

end LoopGT.BudgetAggregation.Challenges.MeanDistanceL1ManyProjects.Calibration
