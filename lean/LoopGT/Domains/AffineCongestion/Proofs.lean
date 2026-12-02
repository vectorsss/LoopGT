module

public import LoopGT.Domains.AffineCongestion.Statements

/-!
# Domain `affine_congestion`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`.
Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion

theorem familyNonempty : Stmt_nonempty := by
  sorry

theorem sumUpperBound : Stmt_sumUpperBound := by
  sorry

theorem sumLowerBound : Stmt_sumLowerBound := by
  sorry

theorem symmetricSumUpperBound : Stmt_symmetricSumUpperBound := by
  sorry

theorem symmetricSumLowerBound : Stmt_symmetricSumLowerBound := by
  sorry

theorem maxUpperBound : Stmt_maxUpperBound := by
  sorry

theorem maxLowerBound : Stmt_maxLowerBound := by
  sorry

theorem symmetricMaxUpperBound : Stmt_symmetricMaxUpperBound := by
  sorry

theorem symmetricMaxLowerBound : Stmt_symmetricMaxLowerBound := by
  sorry

end LoopGT.AffineCongestion
