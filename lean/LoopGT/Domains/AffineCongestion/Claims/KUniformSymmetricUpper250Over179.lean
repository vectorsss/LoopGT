module

public import LoopGT.Domains.AffineCongestion.Challenges.KUniformSymmetric

/-!
# Solution `k_uniform_symmetric_upper_250_over_179`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`KUniformSymmetricUpper250Over179/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper250Over179

/-- The challenge `k_uniform_symmetric`, side `upper`, at the value `250/179`. -/
def Stmt_solution : Prop :=
  LoopGT.AffineCongestion.Challenges.KUniformSymmetric.upper (250 / 179)

end LoopGT.AffineCongestion.KUniformSymmetricUpper250Over179
