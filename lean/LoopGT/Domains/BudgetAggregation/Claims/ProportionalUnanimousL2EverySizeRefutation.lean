module

public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousL2EverySize

/-!
# Solution `proportional_unanimous_l2_every_size_refutation`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`ProportionalUnanimousL2EverySizeRefutation/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation.ProportionalUnanimousL2EverySizeRefutation

/-- The conjecture of the challenge `proportional_unanimous_l2_every_size` fails. -/
def Stmt_solution : Prop :=
  ¬ LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousL2EverySize.stmt

end LoopGT.BudgetAggregation.ProportionalUnanimousL2EverySizeRefutation
