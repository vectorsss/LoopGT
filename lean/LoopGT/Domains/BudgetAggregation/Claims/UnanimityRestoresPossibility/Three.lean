module

public import LoopGT.Domains.BudgetAggregation.Claims.UnanimityRestoresPossibility.Rule

/-!
# Claim `unanimity_restores_possibility`: three projects

The differences of divisions of three projects form a plane. Every norm on it has an Auerbach basis
`u`, `v` (`exists_auerbach`): `‖u‖ ≤ ‖u + s v‖` and `‖v‖ ≤ ‖v + s u‖` for every `s`. The norm is
monotone along these two axes. The default division gives the project `k` a share proportional to
`|u_k| + |v_k|`. It is the incentre of the triangle of divisions for the `ℓ_1` distance of the
coordinates.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation.UnanimityRestoresPossibility

open Environment

/-! ## Monotone norms -/

theorem Btw.exists_mul {a b c : ℝ} (h : Btw a b c) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a - b = t * (a - c) := by
  by_cases hac : a = c
  · subst hac
    refine ⟨0, le_rfl, zero_le_one, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  · have hne : a - c ≠ 0 := sub_ne_zero.mpr hac
    refine ⟨(a - b) / (a - c), ?_, ?_, (div_mul_cancel₀ _ hne).symm⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · exact div_nonneg (by linarith) (by linarith)
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [div_le_one_of_neg (lt_of_le_of_ne (by linarith) hne)]
        linarith
      · rw [div_le_one (lt_of_le_of_ne (by linarith) hne.symm)]
        linarith

/-- If a seminorm does not decrease from `x` to `x + y`, its largest value between is at `x + y`. -/
theorem seminorm_shrink {V : Type*} [AddCommGroup V] [Module ℝ V] (N : Seminorm ℝ V) {x y : V}
    (h : N x ≤ N (x + y)) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : N (x + t • y) ≤ N (x + y) := by
  have e : x + t • y = (1 - t) • x + t • (x + y) := by module
  rw [e]
  refine (map_add_le_add _ _ _).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (sub_nonneg.mpr h1)]
  nlinarith

/-! ## An Auerbach basis -/

/-- The vector `(a, b, -a - b)`. -/
def vec3 (a b : ℝ) : diffSpace 3 :=
  ⟨![a, b, -a - b], mem_diffSpace_of_sum_eq_zero (by norm_num) (by simp [Fin.sum_univ_three])⟩

/-- The determinant of two vectors of the plane. -/
def det3 (u v : diffSpace 3) : ℝ :=
  u.1 0 * v.1 1 - u.1 1 * v.1 0

theorem third (u : diffSpace 3) : u.1 2 = -u.1 0 - u.1 1 := by
  have := sum_eq_zero_of_mem_diffSpace u.2
  rw [Fin.sum_univ_three] at this
  linarith

theorem det3_smul (a b : ℝ) (u v : diffSpace 3) : det3 (a • u) (b • v) = a * b * det3 u v := by
  simp only [det3, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem det3_add_smul (s : ℝ) (u v : diffSpace 3) : det3 u (v + s • u) = det3 u v := by
  simp only [det3, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem det3_add_smul' (s : ℝ) (u v : diffSpace 3) : det3 (u + s • v) v = det3 u v := by
  simp only [det3, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem ne_zero_of_det3 {u v : diffSpace 3} (h : 0 < det3 u v) : u ≠ 0 ∧ v ≠ 0 := by
  constructor
  · rintro rfl
    simp [det3] at h
  · rintro rfl
    simp [det3] at h

theorem exists_auerbach (N : Seminorm ℝ (diffSpace 3)) (hN : ∀ v, N v = 0 → v = 0) :
    ∃ u v : diffSpace 3, 0 < det3 u v ∧ (∀ s : ℝ, N u ≤ N (u + s • v)) ∧
      ∀ s : ℝ, N v ≤ N (v + s • u) := by
  have hpos : ∀ v, v ≠ 0 → 0 < N v := fun v hv =>
    (apply_nonneg N v).lt_of_ne fun h => hv (hN v h.symm)
  have hcont : Continuous N := N.convexOn.locallyLipschitz.continuous
  let S : Set (diffSpace 3) := Metric.sphere 0 1
  have hS : ∀ x ∈ S, x ≠ 0 := by
    rintro x hx rfl
    simp [S] at hx
  have hnorm : ∀ x : diffSpace 3, x ≠ 0 → ‖x‖⁻¹ • x ∈ S := by
    intro x hx
    have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]
  let f : diffSpace 3 × diffSpace 3 → ℝ := fun x => det3 x.1 x.2 / (N x.1 * N x.2)
  have hscale : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ x y, f (a • x, b • y) = f (x, y) := by
    intro a b ha hb x y
    simp only [f, det3_smul, map_smul_eq_mul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    rw [show a * N x * (b * N y) = a * b * (N x * N y) by ring]
    exact mul_div_mul_left _ _ (mul_pos ha hb).ne'
  have hcompact : IsCompact (S ×ˢ S) := (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)
  have hd : Continuous fun x : diffSpace 3 × diffSpace 3 => det3 x.1 x.2 := by
    have hc : ∀ j, Continuous fun x : diffSpace 3 => x.1 j :=
      fun j => (continuous_apply j).comp continuous_subtype_val
    exact (((hc 0).comp continuous_fst).mul ((hc 1).comp continuous_snd)).sub
      (((hc 1).comp continuous_fst).mul ((hc 0).comp continuous_snd))
  have hfc : ContinuousOn f (S ×ˢ S) := by
    refine hd.continuousOn.div
      ((hcont.comp continuous_fst).mul (hcont.comp continuous_snd)).continuousOn ?_
    rintro x ⟨hx1, hx2⟩
    exact (mul_pos (hpos _ (hS _ hx1)) (hpos _ (hS _ hx2))).ne'
  have hdet : 0 < det3 (vec3 1 0) (vec3 0 1) := by
    simp [det3, vec3]
  obtain ⟨he, hf⟩ := ne_zero_of_det3 hdet
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, hmax⟩ := hcompact.exists_isMaxOn
    ⟨(_, _), hnorm _ he, hnorm _ hf⟩ hfc
  -- The pair is the best of all pairs.
  have hbest : ∀ x y : diffSpace 3, x ≠ 0 → y ≠ 0 → f (x, y) ≤ f (u, v) := by
    intro x y hx hy
    have h := hmax (show (‖x‖⁻¹ • x, ‖y‖⁻¹ • y) ∈ S ×ˢ S from ⟨hnorm x hx, hnorm y hy⟩)
    rwa [Set.mem_ofPred_eq, hscale (inv_pos.mpr (norm_pos_iff.mpr hx))
      (inv_pos.mpr (norm_pos_iff.mpr hy))] at h
  have hu0 := hpos u (hS u hu)
  have hv0 := hpos v (hS v hv)
  have huv : 0 < det3 u v := by
    have h := hbest _ _ he hf
    have h1 : 0 < f (vec3 1 0, vec3 0 1) := div_pos hdet (mul_pos (hpos _ he) (hpos _ hf))
    have h2 : 0 < det3 u v / (N u * N v) := h1.trans_le h
    exact (div_pos_iff_of_pos_right (mul_pos hu0 hv0)).mp h2
  refine ⟨u, v, huv, fun s => ?_, fun s => ?_⟩
  · have hw : 0 < det3 (u + s • v) v := by rwa [det3_add_smul']
    have hw0 := (ne_zero_of_det3 hw).1
    have h := hbest _ _ hw0 (hS v hv)
    simp only [f, det3_add_smul'] at h
    have h2 := (div_le_div_iff_of_pos_left huv (mul_pos (hpos _ hw0) hv0) (mul_pos hu0 hv0)).mp h
    exact le_of_mul_le_mul_right h2 hv0
  · have hw : 0 < det3 u (v + s • u) := by rwa [det3_add_smul]
    have hw0 := (ne_zero_of_det3 hw).2
    have h := hbest _ _ (hS u hu) hw0
    simp only [f, det3_add_smul] at h
    have h2 := (div_le_div_iff_of_pos_left huv (mul_pos hu0 (hpos _ hw0)) (mul_pos hu0 hv0)).mp h
    exact le_of_mul_le_mul_left h2 hu0

/-- `‖a x‖ ≤ ‖a x + s y‖` if `‖x‖ ≤ ‖x + s y‖` for every `s`. -/
theorem scale_axis {V : Type*} [AddCommGroup V] [Module ℝ V] (N : Seminorm ℝ V) {x y : V}
    (h : ∀ s : ℝ, N x ≤ N (x + s • y)) (a s : ℝ) : N (a • x) ≤ N (a • x + s • y) := by
  by_cases ha : a = 0
  · rw [ha, zero_smul, map_zero]
    exact apply_nonneg _ _
  · have e : a • x + s • y = a • (x + (s / a) • y) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ ha]
    rw [e, map_smul_eq_mul, map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

/-! ## The default division -/

/-- The unit divisions and the default are in a general position. Here `k`, `l` and `h` are the
three projects, `l` is not named, and `w_k = |u_k| + |v_k|`. -/
theorem general_position {uk vk uh vh : ℝ} (hD : uk * vh - vk * uh ≠ 0) :
    (uk ≠ 0 ∧ 0 < vh * ((|uk| + |vk|) * vh - (|uh| + |vh|) * vk)) ∨
      (vk ≠ 0 ∧ 0 < uh * ((|uk| + |vk|) * uh - (|uh| + |vh|) * uk)) := by
  by_cases huk : uk = 0
  · subst huk
    have hvk : vk ≠ 0 := by
      rintro rfl
      simp at hD
    have huh : uh ≠ 0 := by
      rintro rfl
      simp at hD
    refine Or.inr ⟨hvk, ?_⟩
    have h1 : 0 < |vk| := abs_pos.mpr hvk
    have h2 : 0 < uh ^ 2 := by positivity
    have : uh * ((|(0 : ℝ)| + |vk|) * uh - (|uh| + |vh|) * 0) = |vk| * uh ^ 2 := by
      rw [abs_zero]
      ring
    rw [this]
    exact mul_pos h1 h2
  by_cases hvk : vk = 0
  · subst hvk
    have hvh : vh ≠ 0 := by
      rintro rfl
      simp at hD
    refine Or.inl ⟨huk, ?_⟩
    have h1 : 0 < |uk| := abs_pos.mpr huk
    have h2 : 0 < vh ^ 2 := by positivity
    have : vh * ((|uk| + |(0 : ℝ)|) * vh - (|uh| + |vh|) * 0) = |uk| * vh ^ 2 := by
      rw [abs_zero]
      ring
    rw [this]
    exact mul_pos h1 h2
  by_contra hcon
  push Not at hcon
  have hv := hcon.1 huk
  have hu := hcon.2 hvk
  have pk : 0 < |uk| := abs_pos.mpr huk
  have qk : 0 < |vk| := abs_pos.mpr hvk
  have ph := abs_nonneg uh
  have qh := abs_nonneg vh
  have e1 : (|uk| + |vk|) * |vh| ≤ (|uh| + |vh|) * |vk| := by
    by_cases h0 : vh = 0
    · rw [h0, abs_zero, mul_zero]
      positivity
    · have h1 : vh * vk ≤ |vh| * |vk| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h2 : |vh| * |vh| = vh * vh := abs_mul_abs_self vh
      have h3 : 0 < |vh| := abs_pos.mpr h0
      have h4 : |vh| * ((|uk| + |vk|) * |vh|) ≤ |vh| * ((|uh| + |vh|) * |vk|) := by
        have := mul_le_mul_of_nonneg_left h1 (add_nonneg ph qh)
        nlinarith
      exact le_of_mul_le_mul_left h4 h3
  have e2 : (|uk| + |vk|) * |uh| ≤ (|uh| + |vh|) * |uk| := by
    by_cases h0 : uh = 0
    · rw [h0, abs_zero, mul_zero]
      positivity
    · have h1 : uh * uk ≤ |uh| * |uk| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h2 : |uh| * |uh| = uh * uh := abs_mul_abs_self uh
      have h3 : 0 < |uh| := abs_pos.mpr h0
      have h4 : |uh| * ((|uk| + |vk|) * |uh|) ≤ |uh| * ((|uh| + |vh|) * |uk|) := by
        have := mul_le_mul_of_nonneg_left h1 (add_nonneg ph qh)
        nlinarith
      exact le_of_mul_le_mul_left h4 h3
  have e3 : |uk * vh| = |vk * uh| := by
    rw [abs_mul, abs_mul]
    linarith
  have e4 : uk * vh = -(vk * uh) := by
    rcases abs_eq_abs.mp e3 with h | h
    · exact absurd (by linarith) hD
    · exact h
  have hvh : vh ≠ 0 := by
    intro h
    rw [h, mul_zero] at e4
    apply hD
    rw [h]
    linarith
  have huh : uh ≠ 0 := by
    intro h
    rw [h, mul_zero, neg_zero] at e4
    rcases mul_eq_zero.mp e4 with h' | h'
    · exact huk h'
    · exact hvh h'
  have wk : 0 < |uk| + |vk| := by linarith
  have wh : 0 < |uh| + |vh| := by linarith [abs_pos.mpr hvh]
  have s1 : 0 < vh * vk := by
    have : 0 < (|uk| + |vk|) * vh ^ 2 := by positivity
    have : 0 < (|uh| + |vh|) * (vh * vk) := by nlinarith
    exact (mul_pos_iff_of_pos_left wh).mp this
  have s2 : 0 < uh * uk := by
    have : 0 < (|uk| + |vk|) * uh ^ 2 := by positivity
    have : 0 < (|uh| + |vh|) * (uh * uk) := by nlinarith
    exact (mul_pos_iff_of_pos_left wh).mp this
  have s3 : 0 < (uk * vh) * (vk * uh) := by nlinarith [mul_pos s1 s2]
  rw [e4] at s3
  nlinarith [sq_nonneg (vk * uh)]

/-! ## The rule -/

/-- The coordinates of a division in the basis `u`, `v`. -/
noncomputable def coord3 (u v : diffSpace 3) (p : Division 3) : Fin 2 → ℝ :=
  ![(p.share 0 * v.1 1 - p.share 1 * v.1 0) / det3 u v,
    (u.1 0 * p.share 1 - u.1 1 * p.share 0) / det3 u v]

theorem diff_eq3 {u v : diffSpace 3} (hD : 0 < det3 u v) (p q : Division 3) :
    p.diff q = (coord3 u v p 0 - coord3 u v q 0) • u + (coord3 u v p 1 - coord3 u v q 1) • v := by
  have hp := p.sum_share
  have hq := q.sum_share
  rw [Fin.sum_univ_three] at hp hq
  have hne := hD.ne'
  have h0 : p.share 0 - q.share 0 = (coord3 u v p 0 - coord3 u v q 0) * u.1 0 +
      (coord3 u v p 1 - coord3 u v q 1) * v.1 0 := by
    simp only [coord3, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    unfold det3
    ring
  have h1 : p.share 1 - q.share 1 = (coord3 u v p 0 - coord3 u v q 0) * u.1 1 +
      (coord3 u v p 1 - coord3 u v q 1) * v.1 1 := by
    simp only [coord3, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    unfold det3
    ring
  refine Subtype.ext (funext fun j => ?_)
  simp only [Division.diff, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  fin_cases j
  · exact h0
  · exact h1
  · change p.share 2 - q.share 2 = _ * u.1 2 + _ * v.1 2
    rw [third u, third v]
    linarith

/-- The axes `u` and `v`. -/
noncomputable def axes3 {n : ℕ} {N : Seminorm ℝ (diffSpace 3)} {u v : diffSpace 3}
    (hD : 0 < det3 u v) (hu : ∀ s : ℝ, N u ≤ N (u + s • v)) (hv : ∀ s : ℝ, N v ≤ N (v + s • u)) :
    Axes ⟨n, 3, N⟩ 2 where
  coord := coord3 u v
  inj p q h := by
    refine Division.diff_eq_zero.mp ?_
    rw [diff_eq3 hD p q, h]
    simp
  mono p q q' h := by
    change N (p.diff q) ≤ N (p.diff q')
    rw [diff_eq3 hD p q, diff_eq3 hD p q']
    obtain ⟨a, ha0, ha1, ha⟩ := (h 0).exists_mul
    obtain ⟨b, hb0, hb1, hb⟩ := (h 1).exists_mul
    rw [ha, hb]
    generalize coord3 u v p 0 - coord3 u v q' 0 = s
    generalize coord3 u v p 1 - coord3 u v q' 1 = t
    calc N ((a * s) • u + (b * t) • v) = N ((b * t) • v + a • s • u) := by
          rw [add_comm, smul_smul]
      _ ≤ N ((b * t) • v + s • u) := seminorm_shrink N (scale_axis N hv _ _) ha0 ha1
      _ = N (s • u + b • t • v) := by rw [add_comm, smul_smul]
      _ ≤ N (s • u + t • v) := seminorm_shrink N (scale_axis N hu _ _) hb0 hb1

theorem exists_fairRule_three {n : ℕ} {N : Seminorm ℝ (diffSpace 3)}
    (hE : Environment.Valid ⟨n, 3, N⟩) :
    ∃ A : Environment.Mechanism ⟨n, 3, N⟩, IsFairRule ⟨n, 3, N⟩ A := by
  obtain ⟨u, v, hD, hu, hv⟩ := exists_auerbach N hE.norm_definite
  have hu2 := third u
  have hv2 := third v
  have hD' : 0 < u.1 0 * v.1 1 - u.1 1 * v.1 0 := hD
  have hw : ∀ k, 0 < |u.1 k| + |v.1 k| := by
    intro k
    refine (add_nonneg (abs_nonneg _) (abs_nonneg _)).lt_of_ne fun h => hD'.ne' ?_
    have h1 : u.1 k = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (u.1 k), abs_nonneg (v.1 k)])
    have h2 : v.1 k = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (u.1 k), abs_nonneg (v.1 k)])
    fin_cases k
    · change u.1 0 = 0 at h1
      change v.1 0 = 0 at h2
      rw [h1, h2]
      ring
    · change u.1 1 = 0 at h1
      change v.1 1 = 0 at h2
      rw [h1, h2]
      ring
    · change u.1 2 = 0 at h1
      change v.1 2 = 0 at h2
      rw [show u.1 0 = -u.1 1 by linarith, show v.1 0 = -v.1 1 by linarith]
      ring
  have hW : 0 < ∑ k, (|u.1 k| + |v.1 k|) := Finset.sum_pos (fun k _ => hw k) ⟨0, Finset.mem_univ 0⟩
  let z : Division 3 :=
    { share := fun k => (|u.1 k| + |v.1 k|) / ∑ k, (|u.1 k| + |v.1 k|)
      share_nonneg := fun k => (div_pos (hw k) hW).le
      sum_share := by rw [← Finset.sum_div, div_self hW.ne'] }
  refine (axes3 (n := n) hD hu hv).exists_fairRule hE (by norm_num) z ![0, 0, 1]
    (fun k => ![u.1 k, v.1 k]) ?_ ?_ (fun k => ⟨0, 1, fun j _ => ?_⟩)
    (fun k => div_pos (hw k) hW) ?_
  · intro p k
    change Division 3 at p
    have hp := p.sum_share
    rw [Fin.sum_univ_three] at hp
    have hne := hD.ne'
    have h0 : p.share 0 = u.1 0 * coord3 u v p 0 + v.1 0 * coord3 u v p 1 := by
      simp only [coord3, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      unfold det3
      ring
    have h1 : p.share 1 = u.1 1 * coord3 u v p 0 + v.1 1 * coord3 u v p 1 := by
      simp only [coord3, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      unfold det3
      ring
    rw [Fin.sum_univ_two]
    fin_cases k
    · change p.share 0 = 0 + (u.1 0 * coord3 u v p 0 + v.1 0 * coord3 u v p 1)
      linarith
    · change p.share 1 = 0 + (u.1 1 * coord3 u v p 0 + v.1 1 * coord3 u v p 1)
      linarith
    · change p.share 2 = 1 + (u.1 2 * coord3 u v p 0 + v.1 2 * coord3 u v p 1)
      rw [hu2, hv2]
      linarith
  · intro g hg
    have h0 : 0 ≤ u.1 0 * g 0 + v.1 0 * g 1 := by
      simpa [Fin.sum_univ_two] using hg (0 : Fin 3)
    have h1 : 0 ≤ u.1 1 * g 0 + v.1 1 * g 1 := by
      simpa [Fin.sum_univ_two] using hg (1 : Fin 3)
    have h2 : 0 ≤ 1 + (u.1 2 * g 0 + v.1 2 * g 1) := by
      simpa [Fin.sum_univ_two] using hg (2 : Fin 3)
    let q : Division 3 :=
      { share := ![u.1 0 * g 0 + v.1 0 * g 1, u.1 1 * g 0 + v.1 1 * g 1,
          1 + (u.1 2 * g 0 + v.1 2 * g 1)]
        share_nonneg := fun j => by
          fin_cases j
          · exact h0
          · exact h1
          · exact h2
        sum_share := by
          rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [hu2, hv2]
          ring }
    refine ⟨q, ?_⟩
    change coord3 u v q = g
    have hne := hD.ne'
    funext j
    fin_cases j
    · change ((u.1 0 * g 0 + v.1 0 * g 1) * v.1 1 - (u.1 1 * g 0 + v.1 1 * g 1) * v.1 0) /
        det3 u v = g 0
      rw [div_eq_iff hne]
      unfold det3
      ring
    · change (u.1 0 * (u.1 1 * g 0 + v.1 1 * g 1) - u.1 1 * (u.1 0 * g 0 + v.1 0 * g 1)) /
        det3 u v = g 1
      rw [div_eq_iff hne]
      unfold det3
      ring
  · fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  · -- The general position of the default.
    have hne := hD.ne'
    set W := ∑ k, (|u.1 k| + |v.1 k|) with hWdef
    have hsum : W = (|u.1 0| + |v.1 0|) + (|u.1 1| + |v.1 1|) + (|u.1 2| + |v.1 2|) := by
      rw [hWdef, Fin.sum_univ_three]
    have hne' : W ≠ 0 := hW.ne'
    have hpos : 0 < det3 u v ^ 2 * W := mul_pos (pow_pos hD 2) hW
    have z0 : coord3 u v z 0 = ((|u.1 0| + |v.1 0|) * v.1 1 - (|u.1 1| + |v.1 1|) * v.1 0) /
        (W * det3 u v) := by
      change ((|u.1 0| + |v.1 0|) / W * v.1 1 - (|u.1 1| + |v.1 1|) / W * v.1 0) / det3 u v = _
      field_simp
    have z1 : coord3 u v z 1 = (u.1 0 * (|u.1 1| + |v.1 1|) - u.1 1 * (|u.1 0| + |v.1 0|)) /
        (W * det3 u v) := by
      change (u.1 0 * ((|u.1 1| + |v.1 1|) / W) - u.1 1 * ((|u.1 0| + |v.1 0|) / W)) / det3 u v = _
      field_simp
    have e0 : ∀ k, coord3 u v (unitDivision k) 0 =
        (![v.1 1, -v.1 0, 0] : Fin 3 → ℝ) k / det3 u v := by
      intro k
      fin_cases k <;> simp [coord3, unitDivision]
    have e1 : ∀ k, coord3 u v (unitDivision k) 1 =
        (![-u.1 1, u.1 0, 0] : Fin 3 → ℝ) k / det3 u v := by
      intro k
      fin_cases k <;> simp [coord3, unitDivision]
    -- The two products of the condition, for the third project `h`.
    have hprod : ∀ k l h : Fin 3, k ≠ l → k ≠ h → l ≠ h →
        (coord3 u v (unitDivision k) 0 - coord3 u v (unitDivision l) 0) *
            (coord3 u v z 0 - coord3 u v (unitDivision l) 0) =
          v.1 h * ((|u.1 k| + |v.1 k|) * v.1 h - (|u.1 h| + |v.1 h|) * v.1 k) /
            (det3 u v ^ 2 * W) ∧
        (coord3 u v (unitDivision k) 1 - coord3 u v (unitDivision l) 1) *
            (coord3 u v z 1 - coord3 u v (unitDivision l) 1) =
          u.1 h * ((|u.1 k| + |v.1 k|) * u.1 h - (|u.1 h| + |v.1 h|) * u.1 k) /
            (det3 u v ^ 2 * W) ∧
        u.1 k * v.1 h - v.1 k * u.1 h ≠ 0 := by
      intro k l h hkl hkh hlh
      rw [z0, z1, e0, e0, e1, e1]
      have hdet : det3 u v = u.1 0 * v.1 1 - u.1 1 * v.1 0 := rfl
      clear_value W
      generalize det3 u v = δ at *
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      have hl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      have hh : h = 0 ∨ h = 1 ∨ h = 2 := by omega
      rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hkl
        | (rcases hh with rfl | rfl | rfl <;>
            first
            | exact absurd rfl hkh
            | exact absurd rfl hlh
            | (refine ⟨?_, ?_, ?_⟩
               · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                 field_simp
                 rw [hsum, hv2]
                 ring
               · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                 field_simp
                 rw [hsum, hu2]
                 ring
               · intro h0
                 apply hne
                 rw [hdet]
                 try rw [hu2, hv2] at h0
                 linarith))
    intro k l hkl
    have hthird : ∀ k l : Fin 3, k ≠ l → ∃ h : Fin 3, k ≠ h ∧ l ≠ h := by decide
    obtain ⟨h, hkh, hlh⟩ := hthird k l hkl
    obtain ⟨h1, h2, h3⟩ := hprod k l h hkl hkh hlh
    rcases general_position h3 with ⟨hk, h4⟩ | ⟨hk, h4⟩
    · refine ⟨0, hk, ?_⟩
      change 0 < (coord3 u v (unitDivision k) 0 - coord3 u v (unitDivision l) 0) *
        (coord3 u v z 0 - coord3 u v (unitDivision l) 0)
      rw [h1]
      exact div_pos h4 hpos
    · refine ⟨1, hk, ?_⟩
      change 0 < (coord3 u v (unitDivision k) 1 - coord3 u v (unitDivision l) 1) *
        (coord3 u v z 1 - coord3 u v (unitDivision l) 1)
      rw [h2]
      exact div_pos h4 hpos

end LoopGT.BudgetAggregation.UnanimityRestoresPossibility
