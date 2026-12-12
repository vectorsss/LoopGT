module

public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration.Mechanisms

/-!
# Calibration of `proportional_unanimous_four_projects`: a mechanism for the `ℓ_1` norm

The moving phantom mechanism *independent markets* of [FPPV21], Section 5.3, for two voters and
any number of projects. Its phantoms are `0`, `t` and `min(2t, 1)`, and the share of the project
`j` at the reports `p` and `p'` is the median of `p_j`, `p'_j` and the three phantoms, which is

  `g(p_j, p'_j, t) = min(max(min(p_j, p'_j), t), min(max(p_j, p'_j), 2t))`

for `0 ≤ t ≤ 1`; `t` is chosen so that the shares sum to `1`.

Strategy-proofness for the `ℓ_1` norm, in the form used here: for fixed `p'_j` and `t`, the share
is `p_j` cut off below at `L_j(t) = min(t, p'_j)` and above at `U_j(t) = min(2t, max(t, p'_j))`,
and both bounds grow with `t`. The `ℓ_1` distance from `p` to a division `q` is twice the total
excess `∑_j max(q_j - p_j, 0)`, and also twice the total shortfall `∑_j max(p_j - q_j, 0)`. If a
report of voter `0` moves `t` up, every share that exceeded `p_j`, and was therefore `L_j(t)`, does
not go down, so the excess does not shrink; if it moves `t` down, every share short of `p_j`, which
was `U_j(t)`, does not go up, so the shortfall does not shrink.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration

open LoopGT.BudgetAggregation Environment

/-! ## The share of one project -/

/-- The median of `x`, `y`, `0`, `t` and `2t`, for `0 ≤ t ≤ 1` and shares `x` and `y`. -/
def phantomShare (x y t : ℝ) : ℝ :=
  min (max (min x y) t) (min (max x y) (2 * t))

theorem phantomShare_comm (x y t : ℝ) : phantomShare x y t = phantomShare y x t := by
  unfold phantomShare
  rw [min_comm x y, max_comm x y]

theorem phantomShare_nonneg {x y t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ phantomShare x y t :=
  le_min (le_max_of_le_right ht) (le_min (le_max_of_le_left hx) (by linarith))

theorem phantomShare_mono (x y : ℝ) {t t' : ℝ} (h : t ≤ t') :
    phantomShare x y t ≤ phantomShare x y t' :=
  min_le_min (max_le_max le_rfl h) (min_le_min le_rfl (by linarith))

theorem continuous_phantomShare (x y : ℝ) : Continuous fun t => phantomShare x y t := by
  unfold phantomShare
  fun_prop

theorem phantomShare_zero {x y : ℝ} (hx : 0 ≤ x) : phantomShare x y 0 = 0 := by
  unfold phantomShare
  rw [mul_zero, min_eq_right (le_max_of_le_left hx)]
  exact min_eq_right (le_max_right _ _)

theorem le_phantomShare_one {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) : x ≤ phantomShare x y 1 := by
  unfold phantomShare
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem phantomShare_self (x t : ℝ) : phantomShare x x t = min x (2 * t) := by
  unfold phantomShare
  rw [min_self, max_self, ← min_assoc, min_eq_right (le_max_left x t)]

theorem phantomShare_self_le (x t : ℝ) : phantomShare x x t ≤ x := by
  rw [phantomShare_self]
  exact min_le_left _ _

/-- The lower cut-off. -/
theorem le_phantomShare (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) : min t y ≤ phantomShare x y t := by
  unfold phantomShare
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- The upper cut-off. -/
theorem phantomShare_le (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    phantomShare x y t ≤ min (2 * t) (max t y) := by
  unfold phantomShare
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem phantomShare_of_gt {x y t : ℝ} (ht : 0 ≤ t) (h : x < phantomShare x y t) :
    phantomShare x y t = min t y := by
  unfold phantomShare at *
  simp only [min_def, max_def] at *
  split_ifs at * <;> linarith

theorem phantomShare_of_lt {x y t : ℝ} (ht : 0 ≤ t) (h : phantomShare x y t < x) :
    phantomShare x y t = min (2 * t) (max t y) := by
  unfold phantomShare at *
  simp only [min_def, max_def] at *
  split_ifs at * <;> linarith

theorem phantomShare_one_zero {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : phantomShare 1 0 t = t := by
  unfold phantomShare
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem phantomShare_zero_zero {t : ℝ} (h0 : 0 ≤ t) : phantomShare 0 0 t = 0 := by
  rw [phantomShare_self]
  exact min_eq_left (by linarith)

/-! ## The outcome -/

theorem share_le_one' {m : ℕ} (p : Division m) (j : Fin m) : p.share j ≤ 1 := by
  rw [← p.sum_share]
  exact Finset.single_le_sum (fun k _ => p.share_nonneg k) (Finset.mem_univ j)

/-- The sum of the shares at `t`. -/
def phantomSum {m : ℕ} (p q : Division m) (t : ℝ) : ℝ :=
  ∑ j, phantomShare (p.share j) (q.share j) t

theorem phantomSum_comm {m : ℕ} (p q : Division m) (t : ℝ) : phantomSum p q t = phantomSum q p t :=
  Finset.sum_congr rfl fun _ _ => phantomShare_comm _ _ _

theorem exists_phantomTime {m : ℕ} (p q : Division m) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, phantomSum p q t = 1 := by
  have hc : ContinuousOn (phantomSum p q) (Set.Icc 0 1) :=
    (continuous_finsetSum _ fun j _ => continuous_phantomShare _ _).continuousOn
  have h0 : phantomSum p q 0 = 0 :=
    Finset.sum_eq_zero fun j _ => phantomShare_zero (p.share_nonneg j)
  have h1 : 1 ≤ phantomSum p q 1 := by
    have h : ∑ j, p.share j ≤ phantomSum p q 1 :=
      Finset.sum_le_sum fun j _ => le_phantomShare_one (share_le_one' p j) (share_le_one' q j)
    rwa [p.sum_share] at h
  exact intermediate_value_Icc zero_le_one hc ⟨by rw [h0]; norm_num, h1⟩

/-- The value of `t` at which the shares sum to `1`. -/
def phantomTime {m : ℕ} (p q : Division m) : ℝ :=
  Classical.choose (exists_phantomTime p q)

theorem phantomTime_mem {m : ℕ} (p q : Division m) : phantomTime p q ∈ Set.Icc (0 : ℝ) 1 :=
  (Classical.choose_spec (exists_phantomTime p q)).1

theorem phantomSum_phantomTime {m : ℕ} (p q : Division m) : phantomSum p q (phantomTime p q) = 1 :=
  (Classical.choose_spec (exists_phantomTime p q)).2

/-- The outcome of independent markets at the reports `p` and `q`. -/
def phantomOutcome {m : ℕ} (p q : Division m) : Division m where
  share j := phantomShare (p.share j) (q.share j) (phantomTime p q)
  share_nonneg j :=
    phantomShare_nonneg (p.share_nonneg j) (phantomTime_mem p q).1
  sum_share := phantomSum_phantomTime p q

theorem phantomOutcome_share {m : ℕ} (p q : Division m) (j : Fin m) :
    (phantomOutcome p q).share j = phantomShare (p.share j) (q.share j) (phantomTime p q) := rfl

/-- Every `t` at which the shares sum to `1` gives the same shares. -/
theorem phantomOutcome_share_of {m : ℕ} (p q : Division m) {t : ℝ} (ht : phantomSum p q t = 1)
    (j : Fin m) : (phantomOutcome p q).share j = phantomShare (p.share j) (q.share j) t := by
  have key : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → phantomSum p q t₁ = 1 → phantomSum p q t₂ = 1 →
      phantomShare (p.share j) (q.share j) t₁ = phantomShare (p.share j) (q.share j) t₂ := by
    intro t₁ t₂ h h₁ h₂
    have hle : ∀ i ∈ Finset.univ, phantomShare (p.share i) (q.share i) t₁ ≤
        phantomShare (p.share i) (q.share i) t₂ := fun i _ => phantomShare_mono _ _ h
    exact (Finset.sum_eq_sum_iff_of_le hle).mp (h₁.trans h₂.symm) j (Finset.mem_univ j)
  rw [phantomOutcome_share]
  rcases le_total (phantomTime p q) t with h | h
  · exact key _ _ h (phantomSum_phantomTime p q) ht
  · exact (key _ _ h ht (phantomSum_phantomTime p q)).symm

theorem phantomOutcome_comm {m : ℕ} (p q : Division m) :
    phantomOutcome p q = phantomOutcome q p := by
  ext j
  rw [phantomOutcome_share_of p q ((phantomSum_comm p q _).trans (phantomSum_phantomTime q p)) j,
    phantomOutcome_share, phantomShare_comm]

theorem phantomOutcome_self {m : ℕ} (p : Division m) : phantomOutcome p p = p := by
  have hle : ∀ j ∈ Finset.univ, (phantomOutcome p p).share j ≤ p.share j :=
    fun j _ => phantomShare_self_le _ _
  ext j
  exact (Finset.sum_eq_sum_iff_of_le hle).mp ((phantomOutcome p p).sum_share.trans p.sum_share.symm)
    j (Finset.mem_univ j)

theorem phantomShare_unit {m : ℕ} {a b : Fin m} (hab : a ≠ b) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (k : Fin m) : phantomShare ((unitDivision a).share k) ((unitDivision b).share k) t =
      t * ((unitDivision a).share k + (unitDivision b).share k) := by
  have e10 := phantomShare_one_zero h0 h1
  have e00 := phantomShare_zero_zero h0
  by_cases ha : k = a
  · subst ha
    simp [unitDivision, hab, e10]
  · by_cases hb : k = b
    · subst hb
      simp [unitDivision, ha, phantomShare_comm 0 1, e10]
    · simp [unitDivision, ha, hb, e00]

/-- At two different unit divisions the outcome is their mean. -/
theorem phantomOutcome_unit {m : ℕ} {a b : Fin m} (hab : a ≠ b) (j : Fin m) :
    (phantomOutcome (unitDivision a) (unitDivision b)).share j =
      1 / 2 * ((unitDivision a).share j + (unitDivision b).share j) := by
  obtain ⟨h0, h1⟩ := phantomTime_mem (unitDivision a) (unitDivision b)
  have hsum := phantomSum_phantomTime (unitDivision a) (unitDivision b)
  unfold phantomSum at hsum
  simp only [phantomShare_unit hab h0 h1] at hsum
  rw [← Finset.mul_sum, Finset.sum_add_distrib, (unitDivision a).sum_share,
    (unitDivision b).sum_share] at hsum
  rw [phantomOutcome_share, phantomShare_unit hab h0 h1]
  congr 1
  linarith

/-! ## The `ℓ_1` distance -/

theorem taxicab_norm (n m : ℕ) (v : diffSpace m) : (taxicab n m).norm v = ∑ j, |v.1 j| := by
  change ‖(WithLp.toLp 1 v.1 : PiLp 1 fun _ : Fin m => ℝ)‖ = _
  rw [PiLp.norm_eq_of_L1]
  rfl

theorem taxicab_disutility (n m : ℕ) (p q : Division m) :
    (taxicab n m).disutility p q = ∑ j, |p.share j - q.share j| :=
  taxicab_norm n m _

theorem taxicab_valid {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : (taxicab n m).Valid := by
  refine ⟨hn, hm, fun v h => ?_⟩
  rw [taxicab_norm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _] at h
  ext j
  exact abs_eq_zero.mp (h j (Finset.mem_univ j))

theorem taxicab_isLp (n m : ℕ) : (taxicab n m).IsLp 1 := by
  intro v
  rw [taxicab_norm]
  simp

/-- The `ℓ_1` distance is twice the excess. -/
theorem sum_abs_eq_excess {m : ℕ} (p q : Division m) :
    ∑ j, |p.share j - q.share j| = 2 * ∑ j, max (q.share j - p.share j) 0 := by
  have h : ∀ j, |p.share j - q.share j| =
      2 * max (q.share j - p.share j) 0 + (p.share j - q.share j) := by
    intro j
    rcases le_total (p.share j) (q.share j) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, p.sum_share, q.sum_share]
  ring

/-- The `ℓ_1` distance is twice the shortfall. -/
theorem sum_abs_eq_shortfall {m : ℕ} (p q : Division m) :
    ∑ j, |p.share j - q.share j| = 2 * ∑ j, max (p.share j - q.share j) 0 := by
  rw [← sum_abs_eq_excess q p]
  exact Finset.sum_congr rfl fun j _ => abs_sub_comm _ _

/-- Voter `0` does not gain by any report. -/
theorem phantomOutcome_le {n m : ℕ} (p r q : Division m) :
    (taxicab n m).disutility p (phantomOutcome p q) ≤
      (taxicab n m).disutility p (phantomOutcome r q) := by
  obtain ⟨h0, -⟩ := phantomTime_mem p q
  obtain ⟨h0', -⟩ := phantomTime_mem r q
  rw [taxicab_disutility, taxicab_disutility]
  rcases le_total (phantomTime p q) (phantomTime r q) with h | h
  · rw [sum_abs_eq_excess, sum_abs_eq_excess]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) zero_le_two
    rw [phantomOutcome_share, phantomOutcome_share]
    by_cases hj : p.share j < phantomShare (p.share j) (q.share j) (phantomTime p q)
    · have e := phantomShare_of_gt h0 hj
      have h1 := le_phantomShare (r.share j) (q.share j) h0'
      have h2 : min (phantomTime p q) (q.share j) ≤ min (phantomTime r q) (q.share j) :=
        min_le_min h le_rfl
      exact max_le_max (by linarith) le_rfl
    · exact max_le (le_trans (by linarith) (le_max_right _ _)) (le_max_right _ _)
  · rw [sum_abs_eq_shortfall, sum_abs_eq_shortfall]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) zero_le_two
    rw [phantomOutcome_share, phantomOutcome_share]
    by_cases hj : phantomShare (p.share j) (q.share j) (phantomTime p q) < p.share j
    · have e := phantomShare_of_lt h0 hj
      have h1 := phantomShare_le (r.share j) (q.share j) h0'
      have h2 : min (2 * phantomTime r q) (max (phantomTime r q) (q.share j)) ≤
          min (2 * phantomTime p q) (max (phantomTime p q) (q.share j)) :=
        min_le_min (by linarith) (max_le_max h le_rfl)
      exact max_le_max (by linarith) le_rfl
    · exact max_le (le_trans (by linarith) (le_max_right _ _)) (le_max_right _ _)

/-! ## The mechanism -/

/-- Independent markets for two voters and the `ℓ_1` norm. -/
def taxicabPhantom (m : ℕ) : (taxicab 2 m).Mechanism := fun P =>
  phantomOutcome (P (0 : Fin 2)) (P (1 : Fin 2))

theorem taxicabPhantom_strategyProof (m : ℕ) : (taxicab 2 m).StrategyProof (taxicabPhantom m) := by
  intro P i r
  change Fin 2 at i
  fin_cases i
  · simpa [taxicabPhantom] using phantomOutcome_le (n := 2) (P (0 : Fin 2)) r (P (1 : Fin 2))
  · have h := phantomOutcome_le (n := 2) (P (1 : Fin 2)) r (P (0 : Fin 2))
    rw [phantomOutcome_comm (P (1 : Fin 2)), phantomOutcome_comm r] at h
    simpa [taxicabPhantom] using h

theorem taxicabPhantom_unanimous (m : ℕ) : (taxicab 2 m).Unanimous (taxicabPhantom m) :=
  fun p => phantomOutcome_self p

theorem taxicabPhantom_anonymous (m : ℕ) : (taxicab 2 m).Anonymous (taxicabPhantom m) :=
  anonymous_of_comm rfl phantomOutcome phantomOutcome_comm fun _ => rfl

theorem taxicabPhantom_proportional (m : ℕ) : (taxicab 2 m).Proportional (taxicabPhantom m) := by
  intro P hP j
  obtain ⟨a, ha⟩ := hP (0 : Fin 2)
  obtain ⟨b, hb⟩ := hP (1 : Fin 2)
  change _ = 1 / ((2 : ℕ) : ℝ) * ∑ i : Fin 2, (P i).share j
  rw [Fin.sum_univ_two]
  change (phantomOutcome (P (0 : Fin 2)) (P (1 : Fin 2))).share j = _
  rw [ha, hb]
  by_cases hab : a = b
  · subst hab
    rw [phantomOutcome_self]
    push_cast
    ring
  · rw [phantomOutcome_unit hab]
    norm_num

end LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration
