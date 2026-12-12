module

public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects

/-!
# Solution `proportional_unanimous_four_projects_proof`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`ProportionalUnanimousFourProjectsProof/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation.ProportionalUnanimousFourProjectsProof

/-- The conjecture of the challenge `proportional_unanimous_four_projects` holds. -/
def Stmt_solution : Prop :=
  LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.stmt

end LoopGT.BudgetAggregation.ProportionalUnanimousFourProjectsProof
