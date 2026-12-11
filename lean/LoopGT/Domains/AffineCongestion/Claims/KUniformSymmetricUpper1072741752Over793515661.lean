module

public import LoopGT.Domains.AffineCongestion.Challenges.KUniformSymmetric

/-!
# Solution `k_uniform_symmetric_upper_1072741752_over_793515661`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`KUniformSymmetricUpper1072741752Over793515661/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661

/-- The challenge `k_uniform_symmetric`, side `upper`, at the value `1072741752/793515661`. -/
def Stmt_solution : Prop :=
  LoopGT.AffineCongestion.Challenges.KUniformSymmetric.upper (1072741752 / 793515661)

end LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661
