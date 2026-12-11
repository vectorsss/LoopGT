module

public import LoopGT.Domains.BudgetAggregation.Claims.UnanimityRestoresPossibility.Three

/-!
# Claim `unanimity_restores_possibility`: four projects

The norm treats the projects alike. The axes are `(1, -1, 0, 0)`, `(0, 0, 1, -1)` and
`(1, 1, -1, -1)`: how the first pair of projects shares, how the second pair does, and how the two
pairs share the budget. The default is the uniform division. Every `ℓ_p` norm treats the projects
alike.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation.UnanimityRestoresPossibility

open Environment

/-- The vector `(a, b, c, -a - b - c)`. -/
def vec4 (a b c : ℝ) : diffSpace 4 :=
  ⟨![a, b, c, -a - b - c],
    mem_diffSpace_of_sum_eq_zero (by norm_num) (by rw [Fin.sum_univ_four]; simp)⟩

/-- The vector `(r + s, r - s, -r + t, -r - t)`. -/
def axis4 (s t r : ℝ) : diffSpace 4 :=
  vec4 (r + s) (r - s) (-r + t)

/-- A convex even function on a line is monotone away from `0`. -/
theorem seminorm_even {V : Type*} [AddCommGroup V] [Module ℝ V] (N : Seminorm ℝ V) {x y : V}
    (h : N (x - y) = N (x + y)) : N x ≤ N (x + y) := by
  have e : x = (1 / 2 : ℝ) • (x - y) + (1 / 2 : ℝ) • (x + y) := by module
  calc N x = N ((1 / 2 : ℝ) • (x - y) + (1 / 2 : ℝ) • (x + y)) := by rw [← e]
    _ ≤ N ((1 / 2 : ℝ) • (x - y)) + N ((1 / 2 : ℝ) • (x + y)) := map_add_le_add _ _ _
    _ = N (x + y) := by
      rw [map_smul_eq_mul, map_smul_eq_mul, h, Real.norm_of_nonneg (by norm_num)]
      ring

section

variable {n : ℕ} {N : Seminorm ℝ (diffSpace 4)}

theorem axis4_flip_s (hN : ProjectSymmetric ⟨n, 4, N⟩) (s t r : ℝ) :
    N (axis4 (-s) t r) = N (axis4 s t r) := by
  refine hN (Equiv.swap (0 : Fin 4) 1) (axis4 s t r) (axis4 (-s) t r) fun j => ?_
  change Fin 4 at j
  fin_cases j
  · change _ = (axis4 s t r).1 (Equiv.swap (0 : Fin 4) 1 0)
    rw [Equiv.swap_apply_left]
    simp [axis4, vec4]
    ring
  · change _ = (axis4 s t r).1 (Equiv.swap (0 : Fin 4) 1 1)
    rw [Equiv.swap_apply_right]
    simp [axis4, vec4]
  · change _ = (axis4 s t r).1 (Equiv.swap (0 : Fin 4) 1 2)
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    simp [axis4, vec4]
  · change _ = (axis4 s t r).1 (Equiv.swap (0 : Fin 4) 1 3)
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    simp [axis4, vec4]
    ring

theorem axis4_flip_t (hN : ProjectSymmetric ⟨n, 4, N⟩) (s t r : ℝ) :
    N (axis4 s (-t) r) = N (axis4 s t r) := by
  refine hN (Equiv.swap (2 : Fin 4) 3) (axis4 s t r) (axis4 s (-t) r) fun j => ?_
  change Fin 4 at j
  fin_cases j
  · change _ = (axis4 s t r).1 (Equiv.swap (2 : Fin 4) 3 0)
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    simp [axis4, vec4]
  · change _ = (axis4 s t r).1 (Equiv.swap (2 : Fin 4) 3 1)
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    simp [axis4, vec4]
  · change _ = (axis4 s t r).1 (Equiv.swap (2 : Fin 4) 3 2)
    rw [Equiv.swap_apply_left]
    simp [axis4, vec4]
    ring
  · change _ = (axis4 s t r).1 (Equiv.swap (2 : Fin 4) 3 3)
    rw [Equiv.swap_apply_right]
    simp [axis4, vec4]
    ring

theorem axis4_flip_r (hN : ProjectSymmetric ⟨n, 4, N⟩) (s t r : ℝ) :
    N (axis4 s t (-r)) = N (axis4 s t r) := by
  have e : axis4 s t (-r) = -axis4 (-s) (-t) r := by
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j <;> simp [axis4, vec4] <;> ring
  rw [e, map_neg_eq_map, axis4_flip_s hN, axis4_flip_t hN]

theorem axis4_add (s t r s' t' r' : ℝ) :
    axis4 s t r + axis4 s' t' r' = axis4 (s + s') (t + t') (r + r') := by
  refine Subtype.ext (funext fun j => ?_)
  fin_cases j <;> simp [axis4, vec4] <;> ring

theorem axis4_sub (s t r s' t' r' : ℝ) :
    axis4 s t r - axis4 s' t' r' = axis4 (s - s') (t - t') (r - r') := by
  refine Subtype.ext (funext fun j => ?_)
  fin_cases j <;> simp [axis4, vec4] <;> ring

theorem axis4_smul (a s t r : ℝ) : a • axis4 s t r = axis4 (a * s) (a * t) (a * r) := by
  refine Subtype.ext (funext fun j => ?_)
  fin_cases j <;> simp [axis4, vec4] <;> ring

/-- The norm is monotone along the three axes. -/
theorem axis4_mono (hN : ProjectSymmetric ⟨n, 4, N⟩) {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (s t r : ℝ) :
    N (axis4 (a * s) (b * t) (c * r)) ≤ N (axis4 s t r) := by
  have h1 : N (axis4 (a * s) (b * t) (c * r)) ≤ N (axis4 s (b * t) (c * r)) := by
    have h := seminorm_shrink N (x := axis4 0 (b * t) (c * r)) (y := axis4 s 0 0)
      (seminorm_even N (by
        rw [axis4_sub, axis4_add]
        simpa using axis4_flip_s hN s (b * t) (c * r))) ha0 ha1
    rw [axis4_smul, axis4_add, axis4_add] at h
    simpa using h
  have h2 : N (axis4 s (b * t) (c * r)) ≤ N (axis4 s t (c * r)) := by
    have h := seminorm_shrink N (x := axis4 s 0 (c * r)) (y := axis4 0 t 0)
      (seminorm_even N (by
        rw [axis4_sub, axis4_add]
        simpa using axis4_flip_t hN s t (c * r))) hb0 hb1
    rw [axis4_smul, axis4_add, axis4_add] at h
    simpa using h
  have h3 : N (axis4 s t (c * r)) ≤ N (axis4 s t r) := by
    have h := seminorm_shrink N (x := axis4 s t 0) (y := axis4 0 0 r)
      (seminorm_even N (by
        rw [axis4_sub, axis4_add]
        simpa using axis4_flip_r hN s t r)) hc0 hc1
    rw [axis4_smul, axis4_add, axis4_add] at h
    simpa using h
  exact h1.trans (h2.trans h3)

end

/-! ## The rule -/

/-- The coordinates of a division along the three axes. -/
noncomputable def coord4 (p : Division 4) : Fin 3 → ℝ :=
  ![(p.share 0 - p.share 1) / 2, (p.share 2 - p.share 3) / 2,
    (p.share 0 + p.share 1 - p.share 2 - p.share 3) / 4]

theorem share4 (p : Division 4) :
    p.share 0 = 1 / 4 + (coord4 p 2 + coord4 p 0) ∧ p.share 1 = 1 / 4 + (coord4 p 2 - coord4 p 0) ∧
      p.share 2 = 1 / 4 + (-coord4 p 2 + coord4 p 1) ∧
        p.share 3 = 1 / 4 + (-coord4 p 2 - coord4 p 1) := by
  have h := p.sum_share
  rw [Fin.sum_univ_four] at h
  simp only [coord4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem diff_eq4 (p q : Division 4) : p.diff q =
    axis4 (coord4 p 0 - coord4 q 0) (coord4 p 1 - coord4 q 1) (coord4 p 2 - coord4 q 2) := by
  obtain ⟨p0, p1, p2, p3⟩ := share4 p
  obtain ⟨q0, q1, q2, q3⟩ := share4 q
  refine Subtype.ext (funext fun j => ?_)
  fin_cases j
  · change p.share 0 - q.share 0 = _ + _
    linarith
  · change p.share 1 - q.share 1 = _ - _
    linarith
  · change p.share 2 - q.share 2 = -_ + _
    linarith
  · change p.share 3 - q.share 3 = -(_ + _) - (_ - _) - (-_ + _)
    linarith

/-- The three axes. -/
noncomputable def axes4 {n : ℕ} {N : Seminorm ℝ (diffSpace 4)}
    (hN : ProjectSymmetric ⟨n, 4, N⟩) : Axes ⟨n, 4, N⟩ 3 where
  coord := coord4
  inj p q h := by
    refine Division.diff_eq_zero.mp ?_
    rw [diff_eq4 p q, h]
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j <;> simp [axis4, vec4]
  mono p q q' h := by
    change N (p.diff q) ≤ N (p.diff q')
    rw [diff_eq4 p q, diff_eq4 p q']
    obtain ⟨a, ha0, ha1, ha⟩ := (h 0).exists_mul
    obtain ⟨b, hb0, hb1, hb⟩ := (h 1).exists_mul
    obtain ⟨c, hc0, hc1, hc⟩ := (h 2).exists_mul
    rw [ha, hb, hc]
    exact axis4_mono hN ha0 ha1 hb0 hb1 hc0 hc1 _ _ _

/-- How the shares depend on the coordinates. -/
noncomputable def slope4 : Fin 4 → Fin 3 → ℝ :=
  ![![1, 0, 1], ![-1, 0, 1], ![0, 1, -1], ![0, -1, -1]]

/-- The uniform division. -/
noncomputable def uniform4 : Division 4 where
  share _ := 1 / 4
  share_nonneg _ := by norm_num
  sum_share := by simp

theorem exists_fairRule_four {n : ℕ} {N : Seminorm ℝ (diffSpace 4)}
    (hE : Environment.Valid ⟨n, 4, N⟩) (hN : ProjectSymmetric ⟨n, 4, N⟩) :
    ∃ A : Environment.Mechanism ⟨n, 4, N⟩, IsFairRule ⟨n, 4, N⟩ A := by
  refine (axes4 (n := n) hN).exists_fairRule hE (by norm_num) uniform4 (fun _ => 1 / 4) slope4
    ?_ ?_ ?_ (fun k => by simp [uniform4]) ?_
  · intro p k
    change Division 4 at p
    obtain ⟨p0, p1, p2, p3⟩ := share4 p
    change p.share k = 1 / 4 + ∑ j, slope4 k j * coord4 p j
    rw [Fin.sum_univ_three]
    change Fin 4 at k
    fin_cases k
    · simpa [slope4, add_comm] using p0
    · change p.share 1 = _
      rw [p1]
      simp [slope4]
      ring
    · change p.share 2 = _
      rw [p2]
      simp [slope4]
      ring
    · change p.share 3 = _
      rw [p3]
      simp [slope4]
      ring
  · intro g hg
    have h0 := hg (0 : Fin 4)
    have h1 := hg (1 : Fin 4)
    have h2 := hg (2 : Fin 4)
    have h3 := hg (3 : Fin 4)
    simp only [slope4, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 h3
    let q : Division 4 :=
      { share := ![1 / 4 + (g 2 + g 0), 1 / 4 + (g 2 - g 0), 1 / 4 + (-g 2 + g 1),
          1 / 4 + (-g 2 - g 1)]
        share_nonneg := fun j => by
          fin_cases j
          · change 0 ≤ 1 / 4 + (g 2 + g 0)
            linarith
          · change 0 ≤ 1 / 4 + (g 2 - g 0)
            linarith
          · change 0 ≤ 1 / 4 + (-g 2 + g 1)
            linarith
          · change 0 ≤ 1 / 4 + (-g 2 - g 1)
            linarith
        sum_share := by
          rw [Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring }
    refine ⟨q, ?_⟩
    change coord4 q = g
    funext j
    fin_cases j
    · change (1 / 4 + (g 2 + g 0) - (1 / 4 + (g 2 - g 0))) / 2 = g 0
      ring
    · change (1 / 4 + (-g 2 + g 1) - (1 / 4 + (-g 2 - g 1))) / 2 = g 1
      ring
    · change (1 / 4 + (g 2 + g 0) + (1 / 4 + (g 2 - g 0)) - (1 / 4 + (-g 2 + g 1)) -
        (1 / 4 + (-g 2 - g 1))) / 4 = g 2
      ring
  · intro k
    change Fin 4 at k
    fin_cases k
    · exact ⟨0, 2, fun j hj => by fin_cases j <;> simp_all [slope4]⟩
    · exact ⟨0, 2, fun j hj => by fin_cases j <;> simp_all [slope4]⟩
    · exact ⟨1, 2, fun j hj => by fin_cases j <;> simp_all [slope4]⟩
    · exact ⟨1, 2, fun j hj => by fin_cases j <;> simp_all [slope4]⟩
  · have hc : ∀ k : Fin 4, coord4 (unitDivision k) =
        (![![1 / 2, 0, 1 / 4], ![-1 / 2, 0, 1 / 4], ![0, 1 / 2, -1 / 4], ![0, -1 / 2, -1 / 4]] :
          Fin 4 → Fin 3 → ℝ) k := by
      intro k
      funext j
      fin_cases k <;> fin_cases j <;> simp [coord4, unitDivision]
    have hz : coord4 uniform4 = ![0, 0, 0] := by
      funext j
      fin_cases j <;> simp [coord4, uniform4]
    intro k l hkl
    change Fin 4 at k l
    change ∃ j : Fin 3, slope4 k j ≠ 0 ∧ 0 < (coord4 (unitDivision k) j -
      coord4 (unitDivision l) j) * (coord4 uniform4 j - coord4 (unitDivision l) j)
    rw [hc, hc, hz]
    fin_cases k <;> fin_cases l <;>
      first
      | exact absurd rfl hkl
      | (refine ⟨0, ?_, ?_⟩ <;> norm_num [slope4] <;> done)
      | (refine ⟨1, ?_, ?_⟩ <;> norm_num [slope4] <;> done)
      | (refine ⟨2, ?_, ?_⟩ <;> norm_num [slope4])

/-- The `ℓ_p` norms treat the projects alike. -/
theorem projectSymmetric_of_isLp {E : Environment} {p : ℝ} (hE : E.IsLp p) :
    ProjectSymmetric E := by
  intro σ v w h
  rw [hE, hE]
  congr 1
  rw [← Equiv.sum_comp σ fun j => |v.1 j| ^ p]
  exact Finset.sum_congr rfl fun j _ => by rw [h]

end LoopGT.BudgetAggregation.UnanimityRestoresPossibility
