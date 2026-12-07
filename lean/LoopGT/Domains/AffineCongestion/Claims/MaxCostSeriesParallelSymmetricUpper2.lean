module

public import LoopGT.Domains.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric

/-!
# Solution `max_cost_series_parallel_symmetric_upper_2`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`MaxCostSeriesParallelSymmetricUpper2/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricUpper2

/-- The challenge `max_cost_series_parallel_symmetric`, side `upper`, at the value `2`. -/
def Stmt_solution : Prop :=
  LoopGT.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric.upper 2

end LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricUpper2
