module

public import LoopGT.Domains.BudgetAggregation.Lemmas.Geometry

/-!
# Solution `proportional_unanimous_four_projects_proof`: the cube coordinates

The regular tetrahedron of the divisions of four projects is inscribed in a cube. A vector `v` of
`ℝ⁴` whose coordinates sum to `0` has the cube coordinates

  `a = v_0 + v_1 - v_2 - v_3`, `b = v_0 - v_1 + v_2 - v_3`, `c = v_0 - v_1 - v_2 + v_3`,

and it is `cubeVec a b c = ((a + b + c) / 4, (a - b - c) / 4, (-a + b - c) / 4, (-a - b + c) / 4)`.
A permutation of the projects acts on `(a, b, c)` as a permutation of the three coordinates with an
even number of changes of sign; with `‖-v‖ = ‖v‖`, a norm that does not change under the
permutations of the projects does not change under any permutation of `(a, b, c)` or any change of
sign. Such a norm is monotone (`norm_cubeVec_mono`): if `|a| ≤ |a'|`, `|b| ≤ |b'|` and `|c| ≤ |c'|`,
then `‖cubeVec a b c‖ ≤ ‖cubeVec a' b' c'‖`, since `cubeVec a b c` is a convex combination of
`cubeVec a' b c` and `cubeVec (-a') b c`, and so on for the other coordinates.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.ProportionalUnanimousFourProjectsProof

open LoopGT.BudgetAggregation

/-- The first cube coordinate `v_0 + v_1 - v_2 - v_3`. -/
def cx (v : Fin 4 → ℝ) : ℝ := v 0 + v 1 - v 2 - v 3

/-- The second cube coordinate `v_0 - v_1 + v_2 - v_3`. -/
def cy (v : Fin 4 → ℝ) : ℝ := v 0 - v 1 + v 2 - v 3

/-- The third cube coordinate `v_0 - v_1 - v_2 + v_3`. -/
def cz (v : Fin 4 → ℝ) : ℝ := v 0 - v 1 - v 2 + v 3

/-- The vector with the cube coordinates `a`, `b` and `c` and coordinates that sum to `0`. -/
def cube (a b c : ℝ) : Fin 4 → ℝ :=
  ![(a + b + c) / 4, (a - b - c) / 4, (-a + b - c) / 4, (-a - b + c) / 4]

theorem cube_mem (a b c : ℝ) : cube a b c ∈ diffSpace 4 := by
  refine mem_diffSpace_of_sum_eq_zero (by norm_num) ?_
  simp only [Fin.sum_univ_four, cube]
  simp
  ring

/-- `cube a b c` as a vector of `diffSpace 4`. -/
def cubeVec (a b c : ℝ) : diffSpace 4 :=
  ⟨cube a b c, cube_mem a b c⟩

theorem eq_cubeVec (v : diffSpace 4) : v = cubeVec (cx v.1) (cy v.1) (cz v.1) := by
  have hs := sum_eq_zero_of_mem_diffSpace v.2
  rw [Fin.sum_univ_four] at hs
  apply Subtype.ext
  funext j
  fin_cases j <;> simp [cubeVec, cube, cx, cy, cz] <;> linarith

theorem cubeVec_combo (a a' b c t : ℝ) (h : a = t * a') :
    cubeVec a b c = ((1 + t) / 2) • cubeVec a' b c + ((1 - t) / 2) • cubeVec (-a') b c := by
  apply Subtype.ext
  funext j
  fin_cases j <;> simp [cubeVec, cube, h] <;> ring

section Norm

variable (N : Seminorm ℝ (diffSpace 4))
  (hN : ∀ (σ : Equiv.Perm (Fin 4)) (v w : diffSpace 4), (∀ j, w.1 j = v.1 (σ j)) → N w = N v)
include hN

/-- The change of sign of the first cube coordinate. -/
theorem norm_cubeVec_neg (a b c : ℝ) : N (cubeVec (-a) b c) = N (cubeVec a b c) := by
  rw [← map_neg_eq_map]
  refine hN ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩ _ _ fun j => ?_
  fin_cases j <;> simp [cubeVec, cube] <;> ring

/-- The exchange of the first two cube coordinates. -/
theorem norm_cubeVec_swap_ab (a b c : ℝ) : N (cubeVec b a c) = N (cubeVec a b c) := by
  refine hN ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ _ _ fun j => ?_
  fin_cases j <;> simp [cubeVec, cube] <;> ring

/-- The exchange of the first and the third cube coordinate. -/
theorem norm_cubeVec_swap_ac (a b c : ℝ) : N (cubeVec c b a) = N (cubeVec a b c) := by
  refine hN ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩ _ _ fun j => ?_
  fin_cases j <;> simp [cubeVec, cube] <;> ring

/-- The norm grows with the absolute value of the first cube coordinate. -/
theorem norm_cubeVec_mono_a {a a' : ℝ} (b c : ℝ) (h : |a| ≤ |a'|) :
    N (cubeVec a b c) ≤ N (cubeVec a' b c) := by
  obtain ⟨t, ht, hat⟩ : ∃ t : ℝ, |t| ≤ 1 ∧ a = t * a' := by
    by_cases h0 : a' = 0
    · refine ⟨0, by simp, ?_⟩
      rw [h0, abs_zero] at h
      simpa using abs_nonpos_iff.mp h
    · refine ⟨a / a', ?_, by field_simp⟩
      rw [abs_div, div_le_one (abs_pos.mpr h0)]
      exact h
  have h1 : 0 ≤ (1 + t) / 2 := by linarith [neg_abs_le t]
  have h2 : 0 ≤ (1 - t) / 2 := by linarith [le_abs_self t]
  rw [cubeVec_combo a a' b c t hat]
  refine (map_add_le_add N _ _).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1,
    abs_of_nonneg h2, norm_cubeVec_neg N hN]
  linarith

/-- A norm that does not change under the permutations of the projects is monotone in the absolute
values of the cube coordinates. -/
theorem norm_cubeVec_mono {a a' b b' c c' : ℝ} (ha : |a| ≤ |a'|) (hb : |b| ≤ |b'|)
    (hc : |c| ≤ |c'|) : N (cubeVec a b c) ≤ N (cubeVec a' b' c') := by
  calc N (cubeVec a b c) ≤ N (cubeVec a' b c) := norm_cubeVec_mono_a N hN b c ha
    _ = N (cubeVec b a' c) := (norm_cubeVec_swap_ab N hN _ _ _).symm
    _ ≤ N (cubeVec b' a' c) := norm_cubeVec_mono_a N hN a' c hb
    _ = N (cubeVec a' b' c) := norm_cubeVec_swap_ab N hN _ _ _
    _ = N (cubeVec c b' a') := (norm_cubeVec_swap_ac N hN _ _ _).symm
    _ ≤ N (cubeVec c' b' a') := norm_cubeVec_mono_a N hN b' a' hc
    _ = N (cubeVec a' b' c') := norm_cubeVec_swap_ac N hN _ _ _

end Norm

end LoopGT.BudgetAggregation.ProportionalUnanimousFourProjectsProof
