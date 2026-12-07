module

public import LoopGT.Domains.AffineCongestion.Challenges.MaxCostStrategySize

/-!
# Solution `max_cost_strategy_size_upper_0`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`MaxCostStrategySizeUpper0/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.MaxCostStrategySizeUpper0

/-- The challenge `max_cost_strategy_size`, side `upper`, at the value `0`. -/
def Stmt_solution : Prop :=
  LoopGT.AffineCongestion.Challenges.MaxCostStrategySize.upper 0

end LoopGT.AffineCongestion.MaxCostStrategySizeUpper0
