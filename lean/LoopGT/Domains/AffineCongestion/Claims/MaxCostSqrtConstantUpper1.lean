module

public import LoopGT.Domains.AffineCongestion.Challenges.MaxCostSqrtConstant

/-!
# Solution `max_cost_sqrt_constant_upper_1`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`MaxCostSqrtConstantUpper1/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.MaxCostSqrtConstantUpper1

/-- The challenge `max_cost_sqrt_constant`, side `upper`, at the value `1`. -/
def Stmt_solution : Prop :=
  LoopGT.AffineCongestion.Challenges.MaxCostSqrtConstant.upper 1

end LoopGT.AffineCongestion.MaxCostSqrtConstantUpper1
