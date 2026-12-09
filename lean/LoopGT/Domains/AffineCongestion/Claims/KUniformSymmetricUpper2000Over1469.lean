module

public import LoopGT.Domains.AffineCongestion.Challenges.KUniformSymmetric

/-!
# Solution `k_uniform_symmetric_upper_2000_over_1469`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`KUniformSymmetricUpper2000Over1469/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469

/-- The challenge `k_uniform_symmetric`, side `upper`, at the value `2000/1469`. -/
def Stmt_solution : Prop :=
  LoopGT.AffineCongestion.Challenges.KUniformSymmetric.upper (2000 / 1469)

end LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469
