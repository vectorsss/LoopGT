module

public import LoopGT.Domains.AffineCongestion.Challenges.PavingMatroidSymmetric

/-!
# Solution `paving_matroid_symmetric_lower_158_over_107`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`PavingMatroidSymmetricLower158Over107/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.PavingMatroidSymmetricLower158Over107

/-- The challenge `paving_matroid_symmetric`, side `lower`, at the value `158/107`. -/
def Stmt_solution : Prop :=
  LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric.lower (158 / 107)

end LoopGT.AffineCongestion.PavingMatroidSymmetricLower158Over107
