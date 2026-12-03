module

public import LoopGT.Domains.PollutionShapley.Statements

/-!
# Domain `pollution_shapley`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`.
Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley

theorem familyNonempty : Stmt_nonempty := by
  sorry

theorem grandCoalition : Stmt_grandCoalition := by
  sorry

theorem cooperativeStock : Stmt_cooperativeStock := by
  sorry

theorem nashEquilibrium : Stmt_nashEquilibrium := by
  sorry

theorem coalitionValue : Stmt_coalitionValue := by
  sorry

theorem shapleyThreePlayers : Stmt_shapleyThreePlayers := by
  sorry

theorem idpThreePlayers : Stmt_idpThreePlayers := by
  sorry

theorem timeConsistentIDP : Stmt_timeConsistentIDP := by
  sorry

theorem convexGame : Stmt_convexGame := by
  sorry

end LoopGT.PollutionShapley
