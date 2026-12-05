module

public import LoopGT.Domains.BimatrixEquilibria.Statements

/-!
# Domain `bimatrix_equilibria`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`.
Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.BimatrixEquilibria

theorem familyNonempty : Stmt_nonempty := by
  sorry

theorem labeledPolytopeEven : Stmt_labeledPolytopeEven := by
  sorry

theorem labeledPolytopeIndex : Stmt_labeledPolytopeIndex := by
  sorry

theorem stableSetBound : Stmt_stableSetBound := by
  sorry

theorem disjointCliqueBound : Stmt_disjointCliqueBound := by
  sorry

theorem facetStableSetBound : Stmt_facetStableSetBound := by
  sorry

end LoopGT.BimatrixEquilibria
