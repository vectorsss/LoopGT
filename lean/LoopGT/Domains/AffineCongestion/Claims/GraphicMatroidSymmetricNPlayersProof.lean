module

public import LoopGT.Domains.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers

/-!
# Solution `graphic_matroid_symmetric_n_players_proof`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`GraphicMatroidSymmetricNPlayersProof/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.GraphicMatroidSymmetricNPlayersProof

/-- The conjecture of the challenge `graphic_matroid_symmetric_n_players` holds. -/
def Stmt_solution : Prop :=
  LoopGT.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers.stmt

end LoopGT.AffineCongestion.GraphicMatroidSymmetricNPlayersProof
