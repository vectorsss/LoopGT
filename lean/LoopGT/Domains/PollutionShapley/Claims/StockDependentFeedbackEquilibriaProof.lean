module

public import LoopGT.Domains.PollutionShapley.Challenges.StockDependentFeedbackEquilibria

/-!
# Solution `stock_dependent_feedback_equilibria_proof`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`StockDependentFeedbackEquilibriaProof/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley.StockDependentFeedbackEquilibriaProof

/-- The conjecture of the challenge `stock_dependent_feedback_equilibria` holds. -/
def Stmt_solution : Prop :=
  LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria.stmt

end LoopGT.PollutionShapley.StockDependentFeedbackEquilibriaProof
