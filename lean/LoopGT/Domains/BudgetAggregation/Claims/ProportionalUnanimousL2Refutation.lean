module

public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousL2

/-!
# Solution `proportional_unanimous_l2_refutation`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`ProportionalUnanimousL2Refutation/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation.ProportionalUnanimousL2Refutation

/-- The conjecture of the challenge `proportional_unanimous_l2` fails. -/
def Stmt_solution : Prop :=
  ¬ LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousL2.stmt

end LoopGT.BudgetAggregation.ProportionalUnanimousL2Refutation
