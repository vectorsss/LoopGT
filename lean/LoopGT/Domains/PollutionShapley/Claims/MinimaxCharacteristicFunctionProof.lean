module

public import LoopGT.Domains.PollutionShapley.Challenges.MinimaxCharacteristicFunction

/-!
# Solution `minimax_characteristic_function_proof`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`MinimaxCharacteristicFunctionProof/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley.MinimaxCharacteristicFunctionProof

/-- The conjecture of the challenge `minimax_characteristic_function` holds. -/
def Stmt_solution : Prop :=
  LoopGT.PollutionShapley.Challenges.MinimaxCharacteristicFunction.stmt

end LoopGT.PollutionShapley.MinimaxCharacteristicFunctionProof
