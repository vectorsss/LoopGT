module

public import LoopGT.Domains.BudgetAggregation.Statements

/-!
# Domain `budget_aggregation`: divisions and distances

The space spanned by the differences of divisions, the disutility as a distance between divisions,
and the equality case of the triangle inequality for a strictly convex norm.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation

/-! ## The space of differences -/

/-- The coordinates of a vector of `diffSpace m` sum to `0`. -/
theorem sum_eq_zero_of_mem_diffSpace {m : ℕ} {v : Fin m → ℝ} (hv : v ∈ diffSpace m) :
    ∑ j, v j = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, q, rfl⟩ := hx
    simp [Finset.sum_sub_distrib, p.sum_share, q.sum_share]
  | zero => simp
  | add x y _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | smul a x _ hx => simp [← Finset.mul_sum, hx]

/-- A vector whose coordinates sum to `0` is in `diffSpace m`: it is `∑_k v_k (e_k - e_0)`. -/
theorem mem_diffSpace_of_sum_eq_zero {m : ℕ} (hm : 0 < m) {v : Fin m → ℝ} (hv : ∑ j, v j = 0) :
    v ∈ diffSpace m := by
  have h : v = ∑ k, v k • ((unitDivision k).share - (unitDivision (⟨0, hm⟩ : Fin m)).share) := by
    ext j
    simp [unitDivision, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, hv]
  rw [h]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩)

theorem Division.diff_add_diff {m : ℕ} (p q r : Division m) :
    p.diff q + q.diff r = p.diff r := by
  ext j
  simp [Division.diff]

theorem Division.neg_diff {m : ℕ} (p q : Division m) : -p.diff q = q.diff p := by
  ext j
  simp [Division.diff]

theorem Division.diff_eq_zero {m : ℕ} {p q : Division m} : p.diff q = 0 ↔ p = q := by
  constructor
  · intro h
    have h' : p.share - q.share = 0 := congrArg Subtype.val h
    exact Division.ext (sub_eq_zero.mp h')
  · rintro rfl
    ext j
    simp [Division.diff]

/-- The division `(1 - t) p + t q`. -/
def Division.mix {m : ℕ} (p q : Division m) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Division m where
  share j := (1 - t) * p.share j + t * q.share j
  share_nonneg j := add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (p.share_nonneg j))
    (mul_nonneg h0 (q.share_nonneg j))
  sum_share := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_share, q.sum_share]

theorem Division.diff_mix {m : ℕ} (r p q : Division m) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    r.diff (p.mix q t h0 h1) = (1 - t) • r.diff p + t • r.diff q := by
  ext j
  simp only [Division.diff, Division.mix, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A division on the segment between two divisions is a mixture of them. -/
theorem Division.exists_mix {m : ℕ} {p q z : Division m}
    (hz : z.share ∈ segment ℝ p.share q.share) :
    ∃ (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1), z = p.mix q t h0 h1 := by
  rw [segment_eq_image] at hz
  obtain ⟨t, ⟨h0, h1⟩, h⟩ := hz
  refine ⟨t, h0, h1, Division.ext ?_⟩
  rw [← h]
  ext j
  simp [Division.mix]

theorem Division.mix_mem_segment {m : ℕ} (p q : Division m) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (p.mix q t h0 h1).share ∈ segment ℝ p.share q.share := by
  rw [segment_eq_image]
  refine ⟨t, ⟨h0, h1⟩, ?_⟩
  ext j
  simp [Division.mix]

/-! ## Lines -/

/-- With at least three projects, some division is off the line through two given ones. -/
theorem exists_notMem_line {m : ℕ} (hm : 3 ≤ m)
    (u v : Division m) : ∃ z : Division m, z ≠ u ∧
      ∀ t : ℝ, z.share ≠ u.share + t • (v.share - u.share) := by
  by_contra hcon
  push Not at hcon
  have hline : ∀ z : Division m, ∃ t : ℝ, z.share = u.share + t • (v.share - u.share) := by
    intro z
    by_cases hz : z = u
    · exact ⟨0, by simp [hz]⟩
    · exact hcon z hz
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let c : Fin m := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hac : a ≠ c := by simp [a, c]
  have hbc : b ≠ c := by simp [b, c]
  obtain ⟨r, hr⟩ := hline (unitDivision a)
  obtain ⟨s, hs⟩ := hline (unitDivision b)
  obtain ⟨t, ht⟩ := hline (unitDivision c)
  have ra := congrFun hr a
  have rb := congrFun hr b
  have sa := congrFun hs a
  have sb := congrFun hs b
  have ta := congrFun ht a
  have tb := congrFun ht b
  simp [unitDivision, hab, hab.symm, hac, hbc] at ra rb sa sb ta tb
  set d := v.share a - u.share a
  set d' := v.share b - u.share b
  have h1 : (s - r) * d' = 1 := by linarith
  have h2 : (t - r) * d' = 0 := by linarith
  have h3 : (t - r) * d = -1 := by linarith
  rcases mul_eq_zero.mp h2 with h | h
  · rw [h, zero_mul] at h3
    norm_num at h3
  · rw [h, mul_zero] at h1
    norm_num at h1

/-- The line through `u` and `v` contains every `w` with `u ∈ [v, w]`, for `u ≠ v`. -/
theorem exists_line {m : ℕ} {u v w : Division m} (huv : u ≠ v)
    (h : u.share ∈ segment ℝ v.share w.share) :
    ∃ t : ℝ, w.share = u.share + t • (v.share - u.share) := by
  obtain ⟨s, h0, h1, hs⟩ := Division.exists_mix h
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply huv
    rw [hs]
    ext j
    simp [Division.mix]
  refine ⟨-((1 - s) / s), ?_⟩
  have hj : ∀ j, u.share j = (1 - s) * v.share j + s * w.share j := fun j =>
    congrFun (congrArg Division.share hs) j
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [hj j]
  field_simp
  ring

/-! ## The disutility as a distance -/

namespace Environment

variable {E : Environment}

theorem disutility_nonneg (p q : Division E.numProjects) : 0 ≤ E.disutility p q :=
  apply_nonneg _ _

theorem disutility_self (p : Division E.numProjects) : E.disutility p p = 0 := by
  rw [disutility, Division.diff_eq_zero.mpr rfl, map_zero]

theorem disutility_comm (p q : Division E.numProjects) :
    E.disutility p q = E.disutility q p := by
  rw [disutility, disutility, ← Division.neg_diff q p, map_neg_eq_map]

theorem disutility_triangle (p q r : Division E.numProjects) :
    E.disutility p r ≤ E.disutility p q + E.disutility q r := by
  rw [disutility, ← Division.diff_add_diff p q r]
  exact map_add_le_add _ _ _

theorem Valid.eq_of_disutility_eq_zero (hE : E.Valid) {p q : Division E.numProjects}
    (h : E.disutility p q = 0) : p = q :=
  Division.diff_eq_zero.mp (hE.norm_definite _ h)

theorem Valid.disutility_pos (hE : E.Valid) {p q : Division E.numProjects} (h : p ≠ q) :
    0 < E.disutility p q :=
  (disutility_nonneg p q).lt_of_ne fun h0 => h (hE.eq_of_disutility_eq_zero h0.symm)

/-- The disutility from a mixture is at most the mixture of the disutilities. -/
theorem disutility_mix_le (r p q : Division E.numProjects) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    E.disutility r (p.mix q t h0 h1) ≤ (1 - t) * E.disutility r p + t * E.disutility r q := by
  rw [disutility, Division.diff_mix]
  refine (map_add_le_add _ _ _).trans (le_of_eq ?_)
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (sub_nonneg.mpr h1)]
  rfl

theorem disutility_mix_left (p q : Division E.numProjects) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    E.disutility p (p.mix q t h0 h1) = t * E.disutility p q := by
  rw [disutility, Division.diff_mix, Division.diff_eq_zero.mpr rfl, smul_zero, zero_add,
    map_smul_eq_mul, Real.norm_of_nonneg h0]
  rfl

theorem disutility_mix_right (p q : Division E.numProjects) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    E.disutility q (p.mix q t h0 h1) = (1 - t) * E.disutility q p := by
  rw [disutility, Division.diff_mix, Division.diff_eq_zero.mpr rfl, smul_zero, add_zero,
    map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.mpr h1)]
  rfl

/-! ## Strict convexity -/

/-- For a strictly convex norm, two nonzero vectors `u` and `v` with `‖u + v‖ = ‖u‖ + ‖v‖` and
`‖u‖ ≤ ‖v‖` lie on one ray. -/
theorem StrictlyConvex.sameRay_of_le (hE : E.StrictlyConvex) {u v : diffSpace E.numProjects}
    (hu : 0 < E.norm u) (huv : E.norm u ≤ E.norm v) (h : E.norm (u + v) = E.norm u + E.norm v) :
    E.norm v • u = E.norm u • v := by
  set a := E.norm u with ha
  set b := E.norm v with hb
  have hb0 : 0 < b := hu.trans_le huv
  by_contra hne
  have hx : E.norm (a⁻¹ • u) = 1 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), ← ha, inv_mul_cancel₀ hu.ne']
  have hy : E.norm (b⁻¹ • v) = 1 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hb0.le), ← hb,
      inv_mul_cancel₀ hb0.ne']
  have hxy : a⁻¹ • u ≠ b⁻¹ • v := by
    intro he
    apply hne
    have := congrArg (fun w => (a * b) • w) he
    simp only [smul_smul] at this
    rw [show a * b * a⁻¹ = b by field_simp, show a * b * b⁻¹ = a by field_simp] at this
    exact this
  have hlt := hE _ _ hx hy hxy
  have hdec : u + v =
      (2 * a) • ((1 / 2 : ℝ) • (a⁻¹ • u + b⁻¹ • v)) + (b - a) • (b⁻¹ • v) := by
    simp only [smul_add, smul_smul]
    rw [add_assoc, ← add_smul, show 2 * a * (1 / 2 * a⁻¹) = 1 by field_simp,
      show 2 * a * (1 / 2 * b⁻¹) + (b - a) * b⁻¹ = 1 by field_simp; ring, one_smul, one_smul]
  have hle : E.norm (u + v) ≤
      2 * a * E.norm ((1 / 2 : ℝ) • (a⁻¹ • u + b⁻¹ • v)) + (b - a) * E.norm (b⁻¹ • v) := by
    rw [hdec]
    refine (map_add_le_add _ _ _).trans (le_of_eq ?_)
    rw [map_smul_eq_mul _ (2 * a), map_smul_eq_mul _ (b - a), Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)]
  rw [hy, h] at hle
  nlinarith

/-- For a strictly convex norm, two vectors `u` and `v` with `‖u + v‖ = ‖u‖ + ‖v‖` lie on one
ray. -/
theorem StrictlyConvex.sameRay (hE : E.StrictlyConvex) {u v : diffSpace E.numProjects}
    (hu : 0 < E.norm u) (hv : 0 < E.norm v) (h : E.norm (u + v) = E.norm u + E.norm v) :
    E.norm v • u = E.norm u • v := by
  rcases le_total (E.norm u) (E.norm v) with huv | huv
  · exact hE.sameRay_of_le hu huv h
  · exact (hE.sameRay_of_le hv huv (by rw [add_comm, h, add_comm])).symm

/-- The equality case of the triangle inequality for a strictly convex norm. -/
theorem StrictlyConvex.mem_segment (hE : E.StrictlyConvex) (hV : E.Valid)
    {x y z : Division E.numProjects}
    (h : E.disutility x z + E.disutility z y = E.disutility x y) :
    z.share ∈ segment ℝ x.share y.share := by
  by_cases hxz : x = z
  · exact hxz ▸ left_mem_segment ℝ _ _
  by_cases hzy : z = y
  · exact hzy ▸ right_mem_segment ℝ _ _
  have ha := hV.disutility_pos hxz
  have hb := hV.disutility_pos hzy
  have hray := hE.sameRay ha hb (by rw [Division.diff_add_diff]; exact h.symm)
  set a := E.disutility x z with ha'
  set b := E.disutility z y with hb'
  change b • x.diff z = a • z.diff y at hray
  refine ⟨b / (a + b), a / (a + b), by positivity, by positivity, by field_simp; ring, ?_⟩
  ext j
  have hj : b * (x.share j - z.share j) = a * (z.share j - y.share j) :=
    congrFun (congrArg Subtype.val hray) j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith

/-- The triangle inequality is an equality on a segment. -/
theorem disutility_add_of_mem_segment {x y z : Division E.numProjects}
    (h : z.share ∈ segment ℝ x.share y.share) :
    E.disutility x z + E.disutility z y = E.disutility x y := by
  obtain ⟨t, h0, h1, rfl⟩ := Division.exists_mix h
  rw [disutility_comm _ y, disutility_mix_left, disutility_mix_right, disutility_comm y x]
  ring

end Environment

end LoopGT.BudgetAggregation
