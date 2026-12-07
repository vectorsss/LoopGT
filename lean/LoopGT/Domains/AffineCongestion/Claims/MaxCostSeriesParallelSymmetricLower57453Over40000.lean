module

public import LoopGT.Domains.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric

/-!
# Solution `max_cost_series_parallel_symmetric_lower_57453_over_40000`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`MaxCostSeriesParallelSymmetricLower57453Over40000/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricLower57453Over40000

/-- The challenge `max_cost_series_parallel_symmetric`, side `lower`, at the value `57453/40000`. -/
def Stmt_solution : Prop :=
  LoopGT.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric.lower (57453 / 40000)

end LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricLower57453Over40000
