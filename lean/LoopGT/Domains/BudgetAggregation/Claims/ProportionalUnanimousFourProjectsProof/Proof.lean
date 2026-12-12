module

public import LoopGT.Domains.BudgetAggregation.Claims.ProportionalUnanimousFourProjectsProof
public import LoopGT.Domains.BudgetAggregation.Claims.ProportionalUnanimousFourProjectsProof.PartOne
public import LoopGT.Domains.BudgetAggregation.Claims.ProportionalUnanimousFourProjectsProof.PartTwo

/-!
# Solution `proportional_unanimous_four_projects_proof`: proof

Both parts of the conjecture hold.

1. For the `ℓ_2` norm, three projects and every even `n ≥ 2`, no mechanism is strategy-proof,
   unanimous and proportional (`PartOne.lean`): the case `n = 2` is the sealed solution
   `proportional_unanimous_l2_refutation`, and a mechanism for `2 k` voters gives one for two
   voters, each report given to a block of `k` voters.
2. For four projects, every symmetric norm and every `n ≥ 1`, the cube median is strategy-proof,
   unanimous, anonymous and proportional (`PartTwo.lean`). In the coordinates in which the
   tetrahedron of divisions is inscribed in a cube (`Cube.lean`), a symmetric norm does not change
   under the permutations and the changes of sign of the coordinates, so it is monotone in their
   absolute values, and the median of the reports and the uniform phantoms in each coordinate
   (`Median.lean`) is strategy-proof for it, proportional, and stays in the tetrahedron.

The witnesses: the `ℓ_2` environment with two voters and three projects for part 1, and the one with
one voter and four projects for part 2.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.ProportionalUnanimousFourProjectsProof

open LoopGT.BudgetAggregation Challenges.ProportionalUnanimousFourProjects

/-- The `ℓ_2` norm does not change under the permutations of the projects. -/
theorem projectSymmetric_l2 (n m : ℕ) :
    ProjectSymmetric (lpEnvironment n m 2 (by norm_num)) := by
  intro σ v w h
  rw [lpEnvironment_isLp n m (p := 2) (by norm_num) w,
    lpEnvironment_isLp n m (p := 2) (by norm_num) v]
  congr 1
  rw [← Equiv.sum_comp σ (fun j => |v.1 j| ^ (2 : ℝ))]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]

theorem partOne_proof : partOne :=
  ⟨⟨lpEnvironment 2 3 2 (by norm_num),
    lpEnvironment_valid (by norm_num) (by norm_num) (by norm_num),
    lpEnvironment_isLp 2 3 (by norm_num), rfl, even_two, le_rfl⟩, partOne_holds⟩

theorem partTwo_proof : partTwo := by
  refine ⟨⟨lpEnvironment 1 4 2 (by norm_num),
    lpEnvironment_valid (by norm_num) (by norm_num) (by norm_num), rfl,
    projectSymmetric_l2 1 4⟩, ?_⟩
  rintro ⟨n, m, N⟩ hV ⟨hm, hsym⟩
  change m = 4 at hm
  subst hm
  have hn : 0 < n := hV.numVoters_pos
  exact ⟨cubeMedian hn, ⟨cubeMedian_strategyProof N hsym hn, cubeMedian_unanimous N hn,
    cubeMedian_proportional N hn⟩, cubeMedian_anonymous N hn⟩

theorem solution : Stmt_solution :=
  ⟨partOne_proof, partTwo_proof⟩

end LoopGT.BudgetAggregation.ProportionalUnanimousFourProjectsProof
