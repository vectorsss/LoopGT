module

public import LoopGT.Domains.BudgetAggregation.Statements
public import LoopGT.Domains.BudgetAggregation.Lemmas.Geometry

/-!
# Domain `budget_aggregation`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`, which also gives the
source [BXL27] cited here.
Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation

/-- The environment with `n` voters, `m` projects and the norm `max_j |v_j|`. -/
noncomputable def supEnvironment (n m : ℕ) : Environment where
  numVoters := n
  numProjects := m
  norm := normSeminorm ℝ (diffSpace m)

theorem supEnvironment_valid {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : (supEnvironment n m).Valid :=
  ⟨hn, hm, fun v h => norm_eq_zero.mp (show ‖v‖ = 0 from h)⟩

theorem familyNonempty : Stmt_nonempty :=
  ⟨supEnvironment 1 1, supEnvironment_valid one_pos one_pos, trivial⟩

theorem memDiffSpaceIff : Stmt_memDiffSpaceIff :=
  ⟨familyNonempty, fun _ hE _ _ =>
    ⟨sum_eq_zero_of_mem_diffSpace, mem_diffSpace_of_sum_eq_zero hE.numProjects_pos⟩⟩

theorem triangleEquality : Stmt_triangleEquality := by
  sorry

theorem lpStrictlyConvex : Stmt_lpStrictlyConvex := by
  sorry

theorem l1NotStrictlyConvex : Stmt_l1NotStrictlyConvex := by
  sorry

theorem implications : Stmt_implications := by
  sorry

theorem dictatorshipProperties : Stmt_dictatorshipProperties := by
  sorry

theorem reportOutcome : Stmt_reportOutcome := by
  sorry

theorem twoVoterSegment : Stmt_twoVoterSegment := by
  sorry

theorem dictatorshipIff : Stmt_dictatorshipIff := by
  sorry

theorem impossibility : Stmt_impossibility := by
  sorry

theorem lpImpossibility : Stmt_lpImpossibility := by
  sorry

theorem anonymousImpossibility : Stmt_anonymousImpossibility := by
  sorry

theorem groupImpossibility : Stmt_groupImpossibility := by
  sorry

theorem positiveShareImpossibility : Stmt_positiveShareImpossibility := by
  sorry

theorem lpPositiveShareImpossibility : Stmt_lpPositiveShareImpossibility := by
  sorry

end LoopGT.BudgetAggregation
