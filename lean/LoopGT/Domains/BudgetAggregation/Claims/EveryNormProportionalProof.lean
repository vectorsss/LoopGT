module

public import LoopGT.Domains.BudgetAggregation.Challenges.EveryNormProportional

/-!
# Solution `every_norm_proportional_proof`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`EveryNormProportionalProof/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation.EveryNormProportionalProof

/-- The conjecture of the challenge `every_norm_proportional` holds. -/
def Stmt_solution : Prop :=
  LoopGT.BudgetAggregation.Challenges.EveryNormProportional.stmt

end LoopGT.BudgetAggregation.EveryNormProportionalProof
