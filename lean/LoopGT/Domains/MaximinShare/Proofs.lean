module

public import LoopGT.Domains.MaximinShare.Statements

/-!
# Domain `maximin_share`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`.
Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.MaximinShare

theorem familyNonempty : Stmt_nonempty := by
  sorry

theorem mmsIsGreatest : Stmt_mmsIsGreatest := by
  sorry

theorem mmsLeProportional : Stmt_mmsLeProportional := by
  sorry

theorem fewItems : Stmt_fewItems := by
  sorry

theorem allButOneSame : Stmt_allButOneSame := by
  sorry

theorem nineItems : Stmt_nineItems := by
  sorry

theorem nineItemsGap : Stmt_nineItemsGap := by
  sorry

theorem exceedsGapMonotone : Stmt_exceedsGapMonotone := by
  sorry

end LoopGT.MaximinShare
