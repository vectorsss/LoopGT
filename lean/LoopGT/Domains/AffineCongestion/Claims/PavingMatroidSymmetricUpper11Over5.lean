module

public import LoopGT.Domains.AffineCongestion.Challenges.PavingMatroidSymmetric

/-!
# Solution `paving_matroid_symmetric_upper_11_over_5`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`PavingMatroidSymmetricUpper11Over5/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.PavingMatroidSymmetricUpper11Over5

/-- The challenge `paving_matroid_symmetric`, side `upper`, at the value `11/5`. -/
def Stmt_solution : Prop :=
  LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric.upper (11 / 5)

end LoopGT.AffineCongestion.PavingMatroidSymmetricUpper11Over5
