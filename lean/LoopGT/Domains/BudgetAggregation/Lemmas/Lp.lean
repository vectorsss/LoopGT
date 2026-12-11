module

public import LoopGT.Domains.BudgetAggregation.Lemmas.Geometry

/-!
# Domain `budget_aggregation`: the `ℓ_p` norms

The environment with the `ℓ_p` norm, and the strict convexity of that norm for `p > 1`.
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
theorem IsLp.strictlyConvex {E : Environment} {p : ℝ} (hp : 1 < p) (hE : E.IsLp p) :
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

end LoopGT.BudgetAggregation
