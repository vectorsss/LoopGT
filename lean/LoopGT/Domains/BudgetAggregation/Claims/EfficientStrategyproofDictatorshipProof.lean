module

public import LoopGT.Domains.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship

/-!
# Solution `efficient_strategyproof_dictatorship_proof`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`EfficientStrategyproofDictatorshipProof/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation.EfficientStrategyproofDictatorshipProof

/-- The conjecture of the challenge `efficient_strategyproof_dictatorship` holds. -/
def Stmt_solution : Prop :=
  LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.stmt

end LoopGT.BudgetAggregation.EfficientStrategyproofDictatorshipProof
