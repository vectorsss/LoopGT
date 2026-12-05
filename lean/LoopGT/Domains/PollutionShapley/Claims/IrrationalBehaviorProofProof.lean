module

public import LoopGT.Domains.PollutionShapley.Challenges.IrrationalBehaviorProof

/-!
# Solution `irrational_behavior_proof_proof`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`IrrationalBehaviorProofProof/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley.IrrationalBehaviorProofProof

/-- The conjecture of the challenge `irrational_behavior_proof` holds. -/
def Stmt_solution : Prop :=
  LoopGT.PollutionShapley.Challenges.IrrationalBehaviorProof.stmt

end LoopGT.PollutionShapley.IrrationalBehaviorProofProof
