module

public import LoopGT.Domains.BudgetAggregation.Lemmas.Geometry

/-!
# Domain `budget_aggregation`: the `ℓ_p` norms

The environment with the `ℓ_p` norm, the strict convexity of that norm for `p > 1`, and
its failure for `p = 1` with at least three projects.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation

open Environment

/-- The `ℓ_p` norm on `diffSpace m`, the restriction of Mathlib's norm on `PiLp`. -/
noncomputable def lpNorm (m : ℕ) (p : ℝ) (hp : 1 ≤ p) : Seminorm ℝ (diffSpace m) :=
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  (normSeminorm ℝ (PiLp (ENNReal.ofReal p) fun _ : Fin m => ℝ)).comp
    ((WithLp.linearEquiv (ENNReal.ofReal p) ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ
      (diffSpace m).subtype)

theorem lpNorm_apply {m : ℕ} {p : ℝ} (hp : 1 ≤ p) (v : diffSpace m) :
    lpNorm m p hp v = (∑ j, |v.1 j| ^ p) ^ (1 / p) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  change ‖(WithLp.toLp (ENNReal.ofReal p) v.1 : PiLp (ENNReal.ofReal p) fun _ : Fin m => ℝ)‖ = _
  rw [PiLp.norm_eq_sum (by rw [hr]; linarith), hr]
  simp [Real.norm_eq_abs]

/-- The environment with `n` voters, `m` projects and the `ℓ_p` norm. -/
noncomputable def lpEnvironment (n m : ℕ) (p : ℝ) (hp : 1 ≤ p) : Environment where
  numVoters := n
  numProjects := m
  norm := lpNorm m p hp

theorem lpEnvironment_isLp (n m : ℕ) {p : ℝ} (hp : 1 ≤ p) : (lpEnvironment n m p hp).IsLp p :=
  lpNorm_apply hp

theorem lpEnvironment_valid {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp : 1 ≤ p) :
    (lpEnvironment n m p hp).Valid := by
  refine ⟨hn, hm, fun v h => ?_⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have h0 : (WithLp.toLp (ENNReal.ofReal p) v.1 : PiLp (ENNReal.ofReal p) fun _ : Fin m => ℝ) = 0 :=
    norm_eq_zero.mp h
  exact Subtype.ext (congrArg WithLp.ofLp h0)

/-- `|(a + b) / 2|^p ≤ (|a|^p + |b|^p) / 2`, strictly if `a ≠ b`, for `p > 1`. -/
theorem abs_midpoint_rpow {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    |1 / 2 * (a + b)| ^ p ≤ 1 / 2 * |a| ^ p + 1 / 2 * |b| ^ p ∧
      (a ≠ b → |1 / 2 * (a + b)| ^ p < 1 / 2 * |a| ^ p + 1 / 2 * |b| ^ p) := by
  have hp0 : 0 < p := by linarith
  have habs : |1 / 2 * (a + b)| ≤ 1 / 2 * |a| + 1 / 2 * |b| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_add_le a b]
  have h1 : |1 / 2 * (a + b)| ^ p ≤ (1 / 2 * |a| + 1 / 2 * |b|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) habs hp0.le
  have hconv := strictConvexOn_rpow hp
  have h2 : (1 / 2 * |a| + 1 / 2 * |b|) ^ p ≤ 1 / 2 * |a| ^ p + 1 / 2 * |b| ^ p :=
    hconv.convexOn.2 (Set.mem_Ici.mpr (abs_nonneg a)) (Set.mem_Ici.mpr (abs_nonneg b))
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h1.trans h2, fun hab => ?_⟩
  by_cases h : |a| = |b|
  · rcases abs_eq_abs.mp h with h' | h'
    · exact absurd h' hab
    · have hb : b ≠ 0 := by
        rintro rfl
        exact hab (by simpa using h')
      rw [h', neg_add_cancel, mul_zero, abs_zero, Real.zero_rpow hp0.ne', abs_neg]
      have : 0 < |b| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hb) p
      linarith
  · exact h1.trans_lt (hconv.2 (Set.mem_Ici.mpr (abs_nonneg a)) (Set.mem_Ici.mpr (abs_nonneg b)) h
      (by norm_num) (by norm_num) (by norm_num))

/-- The `ℓ_p` norm is strictly convex for `p > 1`. -/
theorem Environment.IsLp.strictlyConvex {E : Environment} {p : ℝ} (hp : 1 < p) (hE : E.IsLp p) :
    E.StrictlyConvex := by
  have hp0 : 0 < p := by linarith
  have hsum : ∀ v, E.norm v = 1 → ∑ j, |v.1 j| ^ p = 1 := by
    intro v hv
    have h0 : 0 ≤ ∑ j, |v.1 j| ^ p := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
    rw [hE v] at hv
    calc ∑ j, |v.1 j| ^ p = ((∑ j, |v.1 j| ^ p) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul h0, one_div_mul_cancel hp0.ne', Real.rpow_one]
      _ = 1 := by rw [hv, Real.one_rpow]
  intro x y hx hy hxy
  obtain ⟨k, hk⟩ : ∃ k, x.1 k ≠ y.1 k := by
    by_contra hcon
    push Not at hcon
    exact hxy (Subtype.ext (funext hcon))
  rw [hE]
  refine Real.rpow_lt_one (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
    (one_div_pos.mpr hp0)
  calc ∑ j, |((1 / 2 : ℝ) • (x + y)).1 j| ^ p
      < ∑ j, (1 / 2 * |x.1 j| ^ p + 1 / 2 * |y.1 j| ^ p) :=
        Finset.sum_lt_sum (fun j _ => (abs_midpoint_rpow hp (x.1 j) (y.1 j)).1)
          ⟨k, Finset.mem_univ k, (abs_midpoint_rpow hp (x.1 k) (y.1 k)).2 hk⟩
    _ = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum x hx, hsum y hy]
        norm_num

/-! ## The `ℓ_1` norm -/

theorem Environment.IsLp.norm_one {E : Environment} (hE : E.IsLp 1) (v : diffSpace E.numProjects) :
    E.norm v = ∑ j, |v.1 j| := by
  rw [hE v]
  simp

/-- The vector `(e_a - e_b) / 2` has `ℓ_1` norm `1`. -/
theorem Environment.IsLp.norm_half_diff {E : Environment} (hE : E.IsLp 1) {a b : Fin E.numProjects}
    (hab : a ≠ b) : E.norm ((1 / 2 : ℝ) • (unitDivision a).diff (unitDivision b)) = 1 := by
  have h : ∀ j, |((1 / 2 : ℝ) • (unitDivision a).diff (unitDivision b)).1 j| =
      (if j = a then 1 / 2 else 0) + (if j = b then 1 / 2 else 0) := by
    intro j
    simp only [Division.diff, unitDivision, Submodule.coe_smul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    by_cases ha : j = a
    · subst ha
      simp only [ite_true, ite_eq_right hab]
      norm_num
    · by_cases hb : j = b
      · simp only [ite_eq_right ha, ite_eq_left hb]
        norm_num
      · simp [ha, hb]
  rw [hE.norm_one, Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib]
  simp
  norm_num

/-- The vector `(2 e_a - e_b - e_c) / 4`, the midpoint of `(e_a - e_b) / 2` and `(e_a - e_c) / 2`,
has `ℓ_1` norm `1`. -/
theorem Environment.IsLp.norm_midpoint {E : Environment} (hE : E.IsLp 1) {a b c : Fin E.numProjects}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    E.norm ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • (unitDivision a).diff (unitDivision b) +
      (1 / 2 : ℝ) • (unitDivision a).diff (unitDivision c))) = 1 := by
  have h : ∀ j, |((1 / 2 : ℝ) • ((1 / 2 : ℝ) • (unitDivision a).diff (unitDivision b) +
      (1 / 2 : ℝ) • (unitDivision a).diff (unitDivision c))).1 j| =
      (if j = a then 1 / 2 else 0) + (if j = b then 1 / 4 else 0) +
        (if j = c then 1 / 4 else 0) := by
    intro j
    simp only [Division.diff, unitDivision, Submodule.coe_smul, Submodule.coe_add, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    by_cases ha : j = a
    · subst ha
      simp only [ite_true, ite_eq_right hab, ite_eq_right hac]
      norm_num
    · by_cases hb : j = b
      · subst hb
        simp only [ite_eq_right ha, ite_true, ite_eq_right hbc]
        norm_num
      · by_cases hc : j = c
        · simp only [ite_eq_right ha, ite_eq_right hb, ite_eq_left hc]
          norm_num
        · simp [ha, hb, hc]
  rw [hE.norm_one, Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  simp
  norm_num

/-- With at least three projects the `ℓ_1` norm is not strictly convex. -/
theorem Environment.IsLp.not_strictlyConvex_one {E : Environment} (hE : E.IsLp 1) (hm : 3 ≤ E.numProjects) :
    ¬ E.StrictlyConvex := by
  intro hc
  let a : Fin E.numProjects := ⟨0, by omega⟩
  let b : Fin E.numProjects := ⟨1, by omega⟩
  let c : Fin E.numProjects := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hac : a ≠ c := by simp [a, c]
  have hbc : b ≠ c := by simp [b, c]
  refine (hc _ _ (hE.norm_half_diff hab) (hE.norm_half_diff hac) fun h => ?_).ne
    (hE.norm_midpoint hab hac hbc)
  have hb := congrFun (congrArg Subtype.val h) b
  simp [Division.diff, unitDivision, hab.symm, hbc] at hb

end LoopGT.BudgetAggregation
