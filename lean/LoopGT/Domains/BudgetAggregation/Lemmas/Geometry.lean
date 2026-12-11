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

end LoopGT.BudgetAggregation
