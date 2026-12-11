module

public import LoopGT.Domains.BudgetAggregation.Challenges.MeanDistanceL1ManyProjects.Calibration
public import LoopGT.Domains.BudgetAggregation.Lemmas.Lp
public import LoopGT.Domains.BudgetAggregation.Lemmas.Mechanisms

/-!
# Calibration of `mean_distance_l1_many_projects`: helper lemmas

The `ℓ_1` norm and its environments, the case of two voters and two projects in terms of the share
of the project `0`, and the uniform phantom mechanism.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.MeanDistanceL1ManyProjects.Calibration

open LoopGT.BudgetAggregation Environment

/-! ## The `ℓ_1` norm -/

theorem taxicab_norm (n m : ℕ) (v : diffSpace m) : (taxicab n m).norm v = ∑ j, |v.1 j| := by
  change ‖(WithLp.toLp 1 v.1 : PiLp 1 fun _ : Fin m => ℝ)‖ = _
  rw [PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

theorem isLp_one_iff (E : Environment) : E.IsLp 1 ↔ ∀ v, E.norm v = ∑ j, |v.1 j| :=
  ⟨fun h v => h.norm_one v, fun h v => by rw [h v]; simp⟩

theorem taxicab_isLp (n m : ℕ) : (taxicab n m).IsLp 1 :=
  (isLp_one_iff _).mpr (taxicab_norm n m)

theorem eq_zero_of_sum_abs {m : ℕ} {v : diffSpace m} (h : ∑ j, |v.1 j| = 0) : v = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg _] at h
  exact Subtype.ext (funext fun j => abs_eq_zero.mp (h j (Finset.mem_univ j)))

theorem taxicab_valid {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : (taxicab n m).Valid :=
  ⟨hn, hm, fun v h => eq_zero_of_sum_abs ((taxicab_norm n m v).symm.trans h)⟩

theorem disutility_eq_lOneDist {E : Environment} (hE : E.IsLp 1) (p q : Division E.numProjects) :
    E.disutility p q = lOneDist p q :=
  hE.norm_one _

/-- The mean of a profile, as the challenge writes it and as a quotient. -/
theorem distanceToMean_eq (E : Environment) (P : E.Profile) (q : Division E.numProjects) :
    distanceToMean E P q = ∑ j, |q.share j - (∑ i, (P i).share j) / (E.numVoters : ℝ)| := by
  unfold distanceToMean
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_div_mul_eq_div]

/-- Two divisions are at `ℓ_1` distance at most `2`, here any division and the mean. -/
theorem distanceToMean_le_two {E : Environment} (hE : E.Valid) (P : E.Profile)
    (q : Division E.numProjects) : distanceToMean E P q ≤ 2 := by
  have hn : (E.numVoters : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.numVoters_pos.ne'
  have hsum : ∑ j, ∑ i, (P i).share j = (E.numVoters : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => (P i).sum_share]
    simp
  calc distanceToMean E P q
      ≤ ∑ j, (q.share j + 1 / (E.numVoters : ℝ) * ∑ i, (P i).share j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := q.share_nonneg j
        have h2 : 0 ≤ 1 / (E.numVoters : ℝ) * ∑ i, (P i).share j :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (P i).share_nonneg j)
        rw [abs_le]
        constructor <;> linarith
    _ = 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, q.sum_share, one_div_mul_cancel hn]
        norm_num

/-- The difference `e_0 - e_1` of two projects has `ℓ_1` norm `2`. -/
theorem sum_abs_unit_diff {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    ∑ j, |((unitDivision a).diff (unitDivision b)).1 j| = 2 := by
  have h : ∀ j, |((unitDivision a).diff (unitDivision b)).1 j| =
      (if j = a then 1 else 0) + (if j = b then 1 else 0) := by
    intro j
    by_cases ha : j = a
    · have hb : j ≠ b := fun hb => hab (ha.symm.trans hb)
      simp [Division.diff, unitDivision, ha, hab]
    · simp [Division.diff, unitDivision, ha, apply_ite abs]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib]
  simp
  norm_num

/-- Two voters and two projects, with the norm `c ‖·‖_1`. -/
def scaled (c : NNReal) : Environment where
  numVoters := 2
  numProjects := 2
  norm := c • (taxicab 2 2).norm

theorem scaled_norm (c : NNReal) (v : diffSpace 2) : (scaled c).norm v = c * ∑ j, |v.1 j| := by
  rw [← taxicab_norm 2 2 v]
  rfl

theorem scaled_norm_eq {c : NNReal} {x : ℝ} (h : (c : ℝ) = x) (v : diffSpace 2) :
    (scaled c).norm v = x * ∑ j, |v.1 j| :=
  h ▸ scaled_norm c v

theorem scaled_valid {c : NNReal} (hc : c ≠ 0) : (scaled c).Valid := by
  refine ⟨two_pos, two_pos, fun v h => eq_zero_of_sum_abs ?_⟩
  have h' := (scaled_norm c v).symm.trans h
  exact (mul_eq_zero.mp h').resolve_left (NNReal.coe_ne_zero.mpr hc)

theorem scaled_not_isLp {c : NNReal} (hc : c ≠ 1) : ¬ (scaled c).IsLp 1 := by
  intro h
  have h1 := (scaled_norm c ((unitDivision 0).diff (unitDivision 1))).symm.trans (h.norm_one _)
  have h2 := sum_abs_unit_diff (m := 2) (a := 0) (b := 1) (by simp)
  have h3 : (c : ℝ) * 2 = 2 := by
    rw [← h2]
    exact h1
  exact hc (NNReal.coe_eq_one.mp (by linarith))

/-! ## Two voters and two projects -/

theorem share_one (p : Division 2) : p.share 1 = 1 - p.share 0 := by
  have h := p.sum_share
  rw [Fin.sum_univ_two] at h
  linarith

theorem share_zero_le (p : Division 2) : p.share 0 ≤ 1 := by
  linarith [share_one p, p.share_nonneg 1]

theorem ext_two {p q : Division 2} (h : p.share 0 = q.share 0) : p = q := by
  ext j
  fin_cases j
  · exact h
  · change p.share 1 = q.share 1
    rw [share_one, share_one, h]

theorem lOneDist_two (p q : Division 2) : lOneDist p q = 2 * |p.share 0 - q.share 0| := by
  rw [lOneDist, Fin.sum_univ_two, share_one, share_one,
    show 1 - p.share 0 - (1 - q.share 0) = -(p.share 0 - q.share 0) by ring, abs_neg]
  ring

theorem distanceToMean_two (P : Fin 2 → Division 2) (q : Division 2) :
    distanceToMean (taxicab 2 2) P q = |2 * q.share 0 - ((P 0).share 0 + (P 1).share 0)| := by
  have h : distanceToMean (taxicab 2 2) P q =
      ∑ j : Fin 2, |q.share j - 1 / ((2 : ℕ) : ℝ) * ∑ i : Fin 2, (P i).share j| := rfl
  rw [h]
  simp only [Fin.sum_univ_two, share_one]
  rw [show 1 - q.share 0 - 1 / ((2 : ℕ) : ℝ) * (1 - (P 0).share 0 + (1 - (P 1).share 0)) =
      -(1 / 2 * (2 * q.share 0 - ((P 0).share 0 + (P 1).share 0))) by push_cast; ring,
    show q.share 0 - 1 / ((2 : ℕ) : ℝ) * ((P 0).share 0 + (P 1).share 0) =
      1 / 2 * (2 * q.share 0 - ((P 0).share 0 + (P 1).share 0)) by push_cast; ring,
    abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

theorem strategyProof_two {A : (Fin 2 → Division 2) → Division 2}
    (h : ∀ (P : Fin 2 → Division 2) (i : Fin 2) (r : Division 2),
      |(P i).share 0 - (A P).share 0| ≤ |(P i).share 0 - (A (Function.update P i r)).share 0|) :
    (taxicab 2 2).StrategyProof A := by
  intro P i r
  rw [disutility_eq_lOneDist (taxicab_isLp 2 2), disutility_eq_lOneDist (taxicab_isLp 2 2)]
  refine (lOneDist_two _ _).le.trans (le_trans ?_ (lOneDist_two _ _).ge)
  linarith [h P i r]

theorem strategyProof_const (q : Division 2) : (taxicab 2 2).StrategyProof (fun _ => q) :=
  fun _ _ _ => le_rfl

/-- The division `(x, 1 - x)`. -/
def ofShare (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Division 2 where
  share := ![x, 1 - x]
  share_nonneg j := by
    fin_cases j
    · exact h0
    · exact sub_nonneg.mpr h1
  sum_share := by
    rw [Fin.sum_univ_two]
    change x + (1 - x) = 1
    ring

theorem ofShare_share_zero {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (ofShare x h0 h1).share 0 = x := rfl

theorem unit_zero_share : (unitDivision (0 : Fin 2)).share 0 = 1 := by simp [unitDivision]

theorem unit_one_share : (unitDivision (1 : Fin 2)).share 0 = 0 := by simp [unitDivision]

theorem half_share : half.share 0 = 1 / 2 := rfl

/-- The mean of two divisions of two projects. -/
def mean (P : Fin 2 → Division 2) : Division 2 :=
  ofShare (((P 0).share 0 + (P 1).share 0) / 2)
    (by linarith [(P 0).share_nonneg 0, (P 1).share_nonneg 0])
    (by linarith [share_zero_le (P 0), share_zero_le (P 1)])

theorem distanceToMean_mean (P : Fin 2 → Division 2) :
    distanceToMean (taxicab 2 2) P (mean P) = 0 := by
  rw [distanceToMean_two, mean, ofShare_share_zero, abs_eq_zero]
  ring

theorem nearerUnit_share (P : Fin 2 → Division 2) :
    (nearerUnit P).share 0 = if 1 / 2 ≤ (P 0).share 0 then 1 else 0 := by
  unfold nearerUnit
  split_ifs
  · exact unit_zero_share
  · exact unit_one_share

/-! ## The uniform phantom mechanism -/

/-- The median of `a`, `b` and `1/2`. -/
def med (a b : ℝ) : ℝ :=
  max (min a b) (min (max a b) (1 / 2))

theorem med_spec (a b : ℝ) :
    (med a b = a ∧ (b ≤ a ∧ a ≤ 1 / 2 ∨ 1 / 2 ≤ a ∧ a ≤ b)) ∨
      (med a b = b ∧ (a ≤ b ∧ b ≤ 1 / 2 ∨ 1 / 2 ≤ b ∧ b ≤ a)) ∨
        (med a b = 1 / 2 ∧ (a ≤ 1 / 2 ∧ 1 / 2 ≤ b ∨ b ≤ 1 / 2 ∧ 1 / 2 ≤ a)) := by
  unfold med
  generalize (1 / 2 : ℝ) = c
  rcases le_total a b with h | h <;> rcases le_total b c with h' | h' <;>
    rcases le_total a c with h'' | h'' <;> simp [*]

theorem med_comm (a b : ℝ) : med a b = med b a := by
  rw [med, med, min_comm a b, max_comm a b]

/-- Replacing the first number does not move the median closer to it. -/
theorem abs_med_le (a a' b : ℝ) : |a - med a b| ≤ |a - med a' b| := by
  rcases med_spec a b with ⟨h, h1 | h1⟩ | ⟨h, h1 | h1⟩ | ⟨h, h1 | h1⟩ <;>
    rcases med_spec a' b with ⟨h', h2 | h2⟩ | ⟨h', h2 | h2⟩ | ⟨h', h2 | h2⟩ <;>
    rw [h, h'] <;>
    first
    | (rw [sub_self, abs_zero]; exact abs_nonneg _)
    | (rw [abs_le]; constructor <;>
        rcases abs_cases (a - a') with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
        rcases abs_cases (a - b) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
        rcases abs_cases (a - 1 / 2) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> linarith)

theorem med_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ med a b := by
  rcases med_spec a b with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

theorem med_le_one {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) : med a b ≤ 1 := by
  rcases med_spec a b with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

/-- The uniform phantom mechanism for two voters and two projects. -/
def phantom (P : Fin 2 → Division 2) : Division 2 :=
  ofShare (med ((P 0).share 0) ((P 1).share 0))
    (med_nonneg ((P 0).share_nonneg 0) ((P 1).share_nonneg 0))
    (med_le_one (share_zero_le _) (share_zero_le _))

theorem phantom_share (P : Fin 2 → Division 2) :
    (phantom P).share 0 = med ((P 0).share 0) ((P 1).share 0) := rfl

theorem phantom_strategyProof : (taxicab 2 2).StrategyProof phantom := by
  refine strategyProof_two fun P i r => ?_
  rw [phantom_share, phantom_share]
  fin_cases i
  · simpa using abs_med_le ((P 0).share 0) (r.share 0) ((P 1).share 0)
  · simpa [med_comm ((P 0).share 0)] using
      abs_med_le ((P 1).share 0) (r.share 0) ((P 0).share 0)

theorem phantom_distance (P : Fin 2 → Division 2) :
    distanceToMean (taxicab 2 2) P (phantom P) ≤ 1 / 2 := by
  rw [distanceToMean_two, phantom_share, abs_le]
  have h0 := (P 0).share_nonneg 0
  have h1 := (P 1).share_nonneg 0
  have h2 := share_zero_le (P 0)
  have h3 := share_zero_le (P 1)
  rcases med_spec ((P 0).share 0) ((P 1).share 0) with
    ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ <;> rw [h] <;> constructor <;> linarith

theorem phantom_singleMinded {P : Fin 2 → Division 2}
    (hP : ∀ i, ∃ j : Fin 2, P i = unitDivision j) :
    distanceToMean (taxicab 2 2) P (phantom P) = 0 := by
  rw [distanceToMean_two, phantom_share, abs_eq_zero]
  have hs : ∀ i, (P i).share 0 = 0 ∨ (P i).share 0 = 1 := by
    intro i
    obtain ⟨j, hj⟩ := hP i
    rw [hj]
    fin_cases j
    · exact Or.inr unit_zero_share
    · exact Or.inl unit_one_share
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rw [h0, h1] <;> norm_num [med]

/-! ## The lower bound -/

/-- With two voters and two projects, no strategy-proof mechanism stays within `r < 1/2`. -/
theorem exceedsDistance_of_lt {r : ℝ} (hr : r < 1 / 2) : exceedsDistance (taxicab 2 2) r := by
  rintro ⟨A, hA, hd⟩
  set P : Fin 2 → Division 2 := fun i => unitDivision i with hP
  set x : Division 2 := A P with hx
  have hV := taxicab_valid two_pos two_pos
  have hu0 : A (Function.update P 0 x) = x := StrategyProof.update_outcome hV hA P (0 : Fin 2)
  have hu1 : A (Function.update P 1 x) = x := StrategyProof.update_outcome hV hA P (1 : Fin 2)
  have h0 := hd (Function.update P 0 x)
  have h1 := hd (Function.update P 1 x)
  rw [hu0, distanceToMean_two, abs_le] at h0
  rw [hu1, distanceToMean_two, abs_le] at h1
  have e0 : (P 0).share 0 = 1 := unit_zero_share
  have e1 : (P 1).share 0 = 0 := unit_one_share
  simp [e1] at h0
  simp [e0] at h1
  linarith [h0.2, h1.1]

end LoopGT.BudgetAggregation.Challenges.MeanDistanceL1ManyProjects.Calibration
