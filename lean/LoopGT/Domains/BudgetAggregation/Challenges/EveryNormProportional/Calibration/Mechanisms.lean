module

public import LoopGT.Domains.BudgetAggregation.Challenges.EveryNormProportional.Calibration.Basic

/-!
# Calibration of `every_norm_proportional`: the mechanisms

The mechanisms that `Calibration.lean` describes: the phantom median, the uniform median, the box
median and the uniform box median, and for the zero seminorm the mean at the single-minded profiles
with any other choice elsewhere.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.EveryNormProportional.Calibration

open LoopGT.BudgetAggregation Environment

/-! ## Two projects -/

/-- With two projects and the `ℓ_1` norm, a division between the reports is Pareto efficient. -/
theorem taxicab_two_paretoEfficient {n : ℕ} {A : (taxicab n 2).Mechanism}
    (h : ∀ P : Fin n → Division 2, (∃ i, (P i).share 0 ≤ (A P).share 0) ∧
      ∃ i, (A P).share 0 ≤ (P i).share 0) : (taxicab n 2).ParetoEfficient A := by
  rintro P ⟨q, hq, k, hk⟩
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h P
  have h1 := hq i
  have h2 := hq j
  rw [taxicab_disutility_two, taxicab_disutility_two] at h1 h2 hk
  rw [abs_of_nonpos (sub_nonpos.mpr hi)] at h1
  rw [abs_of_nonneg (sub_nonneg.mpr hj)] at h2
  have h3 := neg_abs_le ((P i).share 0 - q.share 0)
  have h4 := le_abs_self ((P j).share 0 - q.share 0)
  have h5 : q.share 0 = (A P).share 0 := by linarith
  rw [h5] at hk
  exact lt_irrefl _ hk

/-- With two projects, a mechanism is proportional if the share of the project `0` is the mean at
the single-minded profiles. -/
theorem taxicab_two_proportional {n : ℕ} (hn : 0 < n) {A : (taxicab n 2).Mechanism}
    (h : ∀ P : Fin n → Division 2, (∀ i, (P i).share 0 = 0 ∨ (P i).share 0 = 1) →
      (A P).share 0 = 1 / (n : ℝ) * ∑ i, (P i).share 0) : (taxicab n 2).Proportional A := by
  intro P hP j
  have h0 := h P fun i => by
    obtain ⟨k, hk⟩ := hP i
    rw [hk]
    exact unitDivision_share _ _
  change Fin 2 at j
  fin_cases j
  · exact h0
  · change (A P).share 1 = 1 / (n : ℝ) * ∑ i : Fin n, (P i).share 1
    have h1 : ∀ i : Fin n, (P i).share 1 = 1 - (P i).share 0 := fun i => by
      linarith [sum_two (P i)]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, mul_sub, ← h0]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [one_div_mul_cancel hn']
    linarith [sum_two (A P)]

/-- The phantom median with the constant `t`, for two voters and two projects. -/
def phantom (t : ℝ) : (taxicab 2 2).Mechanism := fun P : Fin 2 → Division 2 =>
  ofShare (med t ((P 0).share 0) ((P 1).share 0))
    (med_nonneg ((P 0).share_nonneg 0) ((P 1).share_nonneg 0))
    (med_le_one (share_le_one _ _) (share_le_one _ _))

theorem phantom_share (t : ℝ) (P : Fin 2 → Division 2) :
    (phantom t P).share 0 = med t ((P 0).share 0) ((P 1).share 0) := rfl

theorem phantom_strategyProof (t : ℝ) : (taxicab 2 2).StrategyProof (phantom t) := by
  intro P i r
  rw [taxicab_disutility_two, taxicab_disutility_two]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  change Fin 2 at i
  fin_cases i
  · exact abs_sub_med_le t _ (r.share 0) _
  · exact abs_sub_med_le' t _ _ (r.share 0)

theorem phantom_paretoEfficient (t : ℝ) : (taxicab 2 2).ParetoEfficient (phantom t) := by
  refine taxicab_two_paretoEfficient fun P => ?_
  rw [phantom_share]
  constructor
  · rcases min_le_iff.mp (min_le_med t ((P 0).share 0) ((P 1).share 0)) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rcases le_max_iff.mp (med_le_max t ((P 0).share 0) ((P 1).share 0)) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

theorem phantom_half_isCounterexample : IsCounterexample (taxicab 2 2) (phantom (1 / 2)) := by
  refine ⟨phantom_strategyProof _, phantom_paretoEfficient _,
    taxicab_two_proportional two_pos fun P hP => ?_⟩
  rw [phantom_share, Fin.sum_univ_two]
  rcases hP 0 with h | h <;> rcases hP 1 with h' | h' <;> rw [h, h'] <;> norm_num [med]

/-- The shares of two unit divisions and of their phantom median with the constant `1/3`. -/
theorem phantom_third_cases {P : Fin 2 → Division 2} (hP : (taxicab 2 2).SingleMinded P) :
    ((P 0).share 0 = 0 ∧ (P 1).share 0 = 0 ∧ (phantom (1 / 3) P).share 0 = 0) ∨
    ((P 0).share 0 = 0 ∧ (P 1).share 0 = 1 ∧ (phantom (1 / 3) P).share 0 = 1 / 3) ∨
    ((P 0).share 0 = 1 ∧ (P 1).share 0 = 0 ∧ (phantom (1 / 3) P).share 0 = 1 / 3) ∨
    ((P 0).share 0 = 1 ∧ (P 1).share 0 = 1 ∧ (phantom (1 / 3) P).share 0 = 1) := by
  have h01 : ∀ i : Fin 2, (P i).share 0 = 0 ∨ (P i).share 0 = 1 := fun i => by
    obtain ⟨k, hk⟩ := hP i
    rw [hk]
    exact unitDivision_share _ _
  rw [phantom_share]
  rcases h01 0 with h | h <;> rcases h01 1 with h' | h' <;> rw [h, h'] <;> norm_num [med]

theorem phantom_third_signProportional : (taxicab 2 2).SignProportional (phantom (1 / 3)) := by
  intro P hP j hj
  change Fin 2 at j
  change 0 < ∑ i : Fin 2, (P i).share j at hj
  rw [Fin.sum_univ_two] at hj
  have s0 := sum_two (P (0 : Fin 2))
  have s1 := sum_two (P (1 : Fin 2))
  have s := sum_two (phantom (1 / 3) P)
  fin_cases j
  · change 0 < (P (0 : Fin 2)).share 0 + (P (1 : Fin 2)).share 0 at hj
    change 0 < (phantom (1 / 3) P).share 0
    rcases phantom_third_cases hP with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ <;>
      linarith
  · change 0 < (P (0 : Fin 2)).share 1 + (P (1 : Fin 2)).share 1 at hj
    change 0 < (phantom (1 / 3) P).share 1
    rcases phantom_third_cases hP with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ <;>
      linarith

theorem phantom_third_positiveShare :
    (taxicab 2 2).SingleMindedPositiveShare (phantom (1 / 3)) := by
  intro P hP i
  change Fin 2 at i
  have u0 : (unitDivision (0 : Fin 2)).share 0 = 1 := rfl
  have u1 : (unitDivision (1 : Fin 2)).share 0 = 0 := rfl
  have key : ((P i).share 0 = 0 ∧ 0 ≤ (phantom (1 / 3) P).share 0 ∧
        (phantom (1 / 3) P).share 0 < 1) ∨
      ((P i).share 0 = 1 ∧ 0 < (phantom (1 / 3) P).share 0 ∧
        (phantom (1 / 3) P).share 0 ≤ 1) := by
    rcases phantom_third_cases hP with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ <;>
      rw [h''] <;>
      fin_cases i <;>
      norm_num [h, h']
  rcases key with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
  · refine ⟨unitDivision 0, ?_⟩
    rw [taxicab_disutility_two, taxicab_disutility_two, h, u0, abs_of_nonpos (by linarith)]
    norm_num
    exact h2
  · refine ⟨unitDivision 1, ?_⟩
    rw [taxicab_disutility_two, taxicab_disutility_two, h, u1, abs_of_nonneg (by linarith)]
    norm_num
    exact h1

theorem phantom_third_not_isCounterexample :
    ¬ IsCounterexample (taxicab 2 2) (phantom (1 / 3)) := by
  rintro ⟨-, -, h⟩
  have h0 := h ![unitDivision 0, unitDivision 1]
    (fun i => by
      change Fin 2 at i
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩) (0 : Fin 2)
  rw [phantom_share, Fin.sum_univ_two] at h0
  norm_num [unitDivision, med] at h0

/-- The uniform median, for three voters and two projects. -/
def uniformMedian : (taxicab 3 2).Mechanism := fun P : Fin 3 → Division 2 =>
  ofShare (uni ((P 0).share 0) ((P 1).share 0) ((P 2).share 0))
    (min_le_uni ((P 0).share_nonneg 0) ((P 1).share_nonneg 0) ((P 2).share_nonneg 0))
    (uni_le_max (share_le_one _ _) (share_le_one _ _) (share_le_one _ _))

theorem uniformMedian_share (P : Fin 3 → Division 2) :
    (uniformMedian P).share 0 = uni ((P 0).share 0) ((P 1).share 0) ((P 2).share 0) := rfl

/-- The uniform median of the numbers `f 0`, `f 1` and `f 2` is between them. -/
theorem uni_between (f : Fin 3 → ℝ) :
    (∃ i, f i ≤ uni (f 0) (f 1) (f 2)) ∧ ∃ i, uni (f 0) (f 1) (f 2) ≤ f i := by
  constructor
  · by_contra hcon
    push Not at hcon
    have h : min (f 0) (min (f 1) (f 2)) ≤ uni (f 0) (f 1) (f 2) :=
      min_le_uni (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_right _ _))
    exact absurd h (not_le.mpr (lt_min (hcon 0) (lt_min (hcon 1) (hcon 2))))
  · by_contra hcon
    push Not at hcon
    have h : uni (f 0) (f 1) (f 2) ≤ max (f 0) (max (f 1) (f 2)) :=
      uni_le_max (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))
    exact absurd h (not_le.mpr (max_lt (hcon 0) (max_lt (hcon 1) (hcon 2))))

theorem uniformMedian_isCounterexample : IsCounterexample (taxicab 3 2) uniformMedian := by
  refine ⟨?_, taxicab_two_paretoEfficient fun P => uni_between fun i => (P i).share 0,
    taxicab_two_proportional three_pos fun P hP => ?_⟩
  · intro P i r
    rw [taxicab_disutility_two, taxicab_disutility_two]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    change Fin 3 at i
    fin_cases i
    · exact abs_sub_uni_le _ (r.share 0) _ _
    · exact abs_sub_uni_le' _ _ (r.share 0) _
    · exact abs_sub_uni_le'' _ _ _ (r.share 0)
  · rw [uniformMedian_share, uni_zero_one (hP 0) (hP 1) (hP 2), Fin.sum_univ_three]
    norm_num

/-! ## Three projects and the norm `|v_0| + |v_1|` -/

/-- With three projects, a mechanism is proportional if the shares of the projects `0` and `1` are
the means at the single-minded profiles. -/
theorem skew_proportional {n : ℕ} (hn : 0 < n) {A : (skew n).Mechanism}
    (h : ∀ P : Fin n → Division 3, (∀ i j, (P i).share j = 0 ∨ (P i).share j = 1) →
      (A P).share 0 = 1 / (n : ℝ) * ∑ i, (P i).share 0 ∧
        (A P).share 1 = 1 / (n : ℝ) * ∑ i, (P i).share 1) : (skew n).Proportional A := by
  intro P hP j
  obtain ⟨h0, h1⟩ := h P fun i j => by
    obtain ⟨k, hk⟩ := hP i
    rw [hk]
    exact unitDivision_share _ _
  change Fin 3 at j
  fin_cases j
  · exact h0
  · exact h1
  · change (A P).share 2 = 1 / (n : ℝ) * ∑ i : Fin n, (P i).share 2
    have h2 : ∀ i : Fin n, (P i).share 2 = 1 - (P i).share 0 - (P i).share 1 := fun i => by
      linarith [sum_three (P i)]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      mul_sub, mul_sub, ← h0, ← h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [one_div_mul_cancel hn']
    linarith [sum_three (A P)]

/-- The box median, for two voters and three projects. -/
def boxMedian : (skew 2).Mechanism := fun P : Fin 2 → Division 3 =>
  ofShares (med (1 / 2) ((P 0).share 0) ((P 1).share 0))
    (med (1 / 2) ((P 0).share 1) ((P 1).share 1))
    (med_nonneg ((P 0).share_nonneg 0) ((P 1).share_nonneg 0))
    (med_nonneg ((P 0).share_nonneg 1) ((P 1).share_nonneg 1))
    (med_add_med_le (share_add_share_le _) (share_add_share_le _))

theorem boxMedian_zero (P : Fin 2 → Division 3) :
    (boxMedian P).share 0 = med (1 / 2) ((P 0).share 0) ((P 1).share 0) := rfl

theorem boxMedian_one (P : Fin 2 → Division 3) :
    (boxMedian P).share 1 = med (1 / 2) ((P 0).share 1) ((P 1).share 1) := rfl

theorem boxMedian_isCounterexample : IsCounterexample (skew 2) boxMedian := by
  refine ⟨?_, ?_, skew_proportional two_pos fun P hP => ?_⟩
  · intro P i r
    change Fin 2 at i
    rw [skew_disutility, skew_disutility]
    fin_cases i
    · exact add_le_add (abs_sub_med_le _ _ (r.share 0) _) (abs_sub_med_le _ _ (r.share 1) _)
    · exact add_le_add (abs_sub_med_le' _ _ _ (r.share 0)) (abs_sub_med_le' _ _ _ (r.share 1))
  · rintro P ⟨q, hq, k, hk⟩
    have hsum : (skew 2).disutility (P (0 : Fin 2)) (boxMedian P) +
        (skew 2).disutility (P (1 : Fin 2)) (boxMedian P) =
          (skew 2).disutility (P (0 : Fin 2)) (P (1 : Fin 2)) := by
      rw [skew_disutility, skew_disutility, skew_disutility, boxMedian_zero, boxMedian_one,
        ← abs_sub_med_add (1 / 2) ((P (0 : Fin 2)).share 0) ((P (1 : Fin 2)).share 0),
        ← abs_sub_med_add (1 / 2) ((P (0 : Fin 2)).share 1) ((P (1 : Fin 2)).share 1)]
      ring
    have htri := disutility_triangle (E := skew 2) (P (0 : Fin 2)) q (P (1 : Fin 2))
    rw [disutility_comm q] at htri
    have h0 := hq (0 : Fin 2)
    have h1 := hq (1 : Fin 2)
    change Fin 2 at k
    fin_cases k
    · change (skew 2).disutility (P (0 : Fin 2)) q <
        (skew 2).disutility (P (0 : Fin 2)) (boxMedian P) at hk
      linarith
    · change (skew 2).disutility (P (1 : Fin 2)) q <
        (skew 2).disutility (P (1 : Fin 2)) (boxMedian P) at hk
      linarith
  · rw [boxMedian_zero, boxMedian_one, Fin.sum_univ_two, Fin.sum_univ_two]
    constructor
    · rcases hP 0 0 with h | h <;> rcases hP 1 0 with h' | h' <;> rw [h, h'] <;> norm_num [med]
    · rcases hP 0 1 with h | h <;> rcases hP 1 1 with h' | h' <;> rw [h, h'] <;> norm_num [med]

/-- The uniform box median, for three voters and three projects. -/
def uniformBox : (skew 3).Mechanism := fun P : Fin 3 → Division 3 =>
  ofShares (uni ((P 0).share 0) ((P 1).share 0) ((P 2).share 0))
    (uni ((P 0).share 1) ((P 1).share 1) ((P 2).share 1))
    (min_le_uni ((P 0).share_nonneg 0) ((P 1).share_nonneg 0) ((P 2).share_nonneg 0))
    (min_le_uni ((P 0).share_nonneg 1) ((P 1).share_nonneg 1) ((P 2).share_nonneg 1))
    (uni_add_uni_le (share_add_share_le _) (share_add_share_le _) (share_add_share_le _))

theorem uniformBox_zero (P : Fin 3 → Division 3) :
    (uniformBox P).share 0 = uni ((P 0).share 0) ((P 1).share 0) ((P 2).share 0) := rfl

theorem uniformBox_one (P : Fin 3 → Division 3) :
    (uniformBox P).share 1 = uni ((P 0).share 1) ((P 1).share 1) ((P 2).share 1) := rfl

theorem uniformBox_strategyProof : (skew 3).StrategyProof uniformBox := by
  intro P i r
  change Fin 3 at i
  rw [skew_disutility, skew_disutility]
  fin_cases i
  · exact add_le_add (abs_sub_uni_le _ (r.share 0) _ _) (abs_sub_uni_le _ (r.share 1) _ _)
  · exact add_le_add (abs_sub_uni_le' _ _ (r.share 0) _) (abs_sub_uni_le' _ _ (r.share 1) _)
  · exact add_le_add (abs_sub_uni_le'' _ _ _ (r.share 0)) (abs_sub_uni_le'' _ _ _ (r.share 1))

theorem uniformBox_proportional : (skew 3).Proportional uniformBox := by
  refine skew_proportional three_pos fun P hP => ?_
  rw [uniformBox_zero, uniformBox_one, uni_zero_one (hP 0 0) (hP 1 0) (hP 2 0),
    uni_zero_one (hP 0 1) (hP 1 1) (hP 2 1), Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num

theorem uniformBox_unanimous : (skew 3).Unanimous uniformBox := fun _ =>
  eq_of_shares (uni_self _) (uni_self _)

/-- Some voter is hurt by a change of one share from the uniform median to `q`, by its size. -/
theorem exists_hurt (f : Fin 3 → ℝ) (q : ℝ) : ∃ i,
    |f i - q| = |f i - uni (f 0) (f 1) (f 2)| + |q - uni (f 0) (f 1) (f 2)| := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := uni_between f
  rcases le_total q (uni (f 0) (f 1) (f 2)) with h | h
  · refine ⟨j, ?_⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring
  · refine ⟨i, ?_⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring

theorem uniformBox_weaklyEfficient : WeaklyEfficient (skew 3) uniformBox := by
  rintro P ⟨q, hq⟩
  obtain ⟨i, hi⟩ := exists_hurt (fun i : Fin 3 => (P i).share 0) (q.share 0)
  obtain ⟨j, hj⟩ := exists_hurt (fun i : Fin 3 => (P i).share 1) (q.share 1)
  simp only [← uniformBox_zero, ← uniformBox_one] at hi hj
  have h1 := hq i
  have h2 := hq j
  rw [skew_disutility, skew_disutility] at h1 h2
  have h3 := abs_sub_le ((P i).share 1) (q.share 1) ((uniformBox P).share 1)
  have h4 := abs_sub_le ((P j).share 0) (q.share 0) ((uniformBox P).share 0)
  linarith

theorem uniformBox_not_paretoEfficient : ¬ (skew 3).ParetoEfficient uniformBox := by
  intro h
  let p0 : Division 3 := ofShares (1 / 2) 0 (by norm_num) le_rfl (by norm_num)
  let p1 : Division 3 := ofShares 0 (1 / 2) le_rfl (by norm_num) (by norm_num)
  let q : Division 3 := ofShares (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have p00 : p0.share 0 = 1 / 2 := rfl
  have p01 : p0.share 1 = 0 := rfl
  have p10 : p1.share 0 = 0 := rfl
  have p11 : p1.share 1 = 1 / 2 := rfl
  have q0 : q.share 0 = 1 / 4 := rfl
  have q1 : q.share 1 = 1 / 4 := rfl
  have e0 : (unitDivision (2 : Fin 3)).share 0 = 0 := rfl
  have e1 : (unitDivision (2 : Fin 3)).share 1 = 0 := rfl
  have u0 : (uniformBox ![p0, p1, unitDivision 2]).share 0 = 1 / 3 := by
    change uni (p0.share 0) (p1.share 0) ((unitDivision (2 : Fin 3)).share 0) = 1 / 3
    rw [p00, p10, e0]
    norm_num [uni]
  have u1 : (uniformBox ![p0, p1, unitDivision 2]).share 1 = 1 / 3 := by
    change uni (p0.share 1) (p1.share 1) ((unitDivision (2 : Fin 3)).share 1) = 1 / 3
    rw [p01, p11, e1]
    norm_num [uni]
  refine h ![p0, p1, unitDivision 2] ⟨q, fun i => ?_, (2 : Fin 3), ?_⟩
  · change Fin 3 at i
    rw [skew_disutility, skew_disutility, u0, u1, q0, q1]
    fin_cases i
    · change |p0.share 0 - _| + |p0.share 1 - _| ≤ |p0.share 0 - _| + |p0.share 1 - _|
      rw [p00, p01]
      norm_num [abs_of_nonneg, abs_of_nonpos]
    · change |p1.share 0 - _| + |p1.share 1 - _| ≤ |p1.share 0 - _| + |p1.share 1 - _|
      rw [p10, p11]
      norm_num [abs_of_nonneg, abs_of_nonpos]
    · change |(unitDivision (2 : Fin 3)).share 0 - _| + |(unitDivision (2 : Fin 3)).share 1 - _| ≤
        |(unitDivision (2 : Fin 3)).share 0 - _| + |(unitDivision (2 : Fin 3)).share 1 - _|
      rw [e0, e1]
      norm_num [abs_of_nonneg, abs_of_nonpos]
  · rw [skew_disutility, skew_disutility, u0, u1, q0, q1]
    change |(unitDivision (2 : Fin 3)).share 0 - _| + |(unitDivision (2 : Fin 3)).share 1 - _| <
      |(unitDivision (2 : Fin 3)).share 0 - _| + |(unitDivision (2 : Fin 3)).share 1 - _|
    rw [e0, e1]
    norm_num [abs_of_nonneg, abs_of_nonpos]

/-! ## The zero seminorm -/

/-- The mean of three divisions. -/
def mean (P : Fin 3 → Division 3) : Division 3 where
  share j := 1 / 3 * ∑ i, (P i).share j
  share_nonneg j := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => (P i).share_nonneg j)
  sum_share := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp [Division.sum_share]

open Classical in
/-- The mean at the single-minded profiles, and `F` at all others. -/
def meanOr (F : degenerate.Mechanism) : degenerate.Mechanism := fun P =>
  if degenerate.SingleMinded P then mean P else F P

theorem meanOr_singleMinded (F : degenerate.Mechanism) {P : degenerate.Profile}
    (hP : degenerate.SingleMinded P) : meanOr F P = mean P :=
  ite_eq_left hP

theorem meanOr_apply (F : degenerate.Mechanism) {P : degenerate.Profile}
    (hP : ¬ degenerate.SingleMinded P) : meanOr F P = F P :=
  ite_eq_right hP

theorem degenerate_disutility (p q : Division 3) : degenerate.disutility p q = 0 := rfl

theorem meanOr_isCounterexample (F : degenerate.Mechanism) :
    IsCounterexample degenerate (meanOr F) := by
  refine ⟨fun _ _ _ => le_refl (0 : ℝ), ?_, fun P hP j => ?_⟩
  · rintro P ⟨q, -, i, hi⟩
    rw [degenerate_disutility, degenerate_disutility] at hi
    exact lt_irrefl _ hi
  · rw [meanOr_singleMinded F hP]
    change 1 / 3 * ∑ i : Fin 3, _ = 1 / ((3 : ℕ) : ℝ) * ∑ i : Fin 3, _
    norm_num

/-- A profile is not single-minded if a reported share is neither `0` nor `1`. -/
theorem not_singleMinded {P : Fin 3 → Division 3} (i j : Fin 3) (h0 : (P i).share j ≠ 0)
    (h1 : (P i).share j ≠ 1) : ¬ degenerate.SingleMinded P := by
  intro h
  obtain ⟨k, hk⟩ := h i
  rcases unitDivision_share k j with h' | h'
  · exact h0 (hk ▸ h')
  · exact h1 (hk ▸ h')

end LoopGT.BudgetAggregation.Challenges.EveryNormProportional.Calibration
