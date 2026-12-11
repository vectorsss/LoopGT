module

public import LoopGT.Domains.BudgetAggregation.Statements

/-!
# Domain `budget_aggregation`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`.
Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation

theorem familyNonempty : Stmt_nonempty := by
  sorry

theorem memDiffSpaceIff : Stmt_memDiffSpaceIff := by
  sorry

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
