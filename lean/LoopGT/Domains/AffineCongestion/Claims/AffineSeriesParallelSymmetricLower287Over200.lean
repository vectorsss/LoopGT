module

public import LoopGT.Domains.AffineCongestion.Challenges.AffineSeriesParallelSymmetric

/-!
# Solution `affine_series_parallel_symmetric_lower_287_over_200`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`AffineSeriesParallelSymmetricLower287Over200/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.AffineSeriesParallelSymmetricLower287Over200

/-- The challenge `affine_series_parallel_symmetric`, side `lower`, at the value `287/200`. -/
def Stmt_solution : Prop :=
  LoopGT.AffineCongestion.Challenges.AffineSeriesParallelSymmetric.lower (287 / 200)

end LoopGT.AffineCongestion.AffineSeriesParallelSymmetricLower287Over200
