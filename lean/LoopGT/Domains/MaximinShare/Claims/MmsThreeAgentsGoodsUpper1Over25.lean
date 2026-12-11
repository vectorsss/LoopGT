module

public import LoopGT.Domains.MaximinShare.Challenges.MmsThreeAgentsGoods

/-!
# Solution `mms_three_agents_goods_upper_1_over_25`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`MmsThreeAgentsGoodsUpper1Over25/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over25

/-- The challenge `mms_three_agents_goods`, side `upper`, at the value `1/25`. -/
def Stmt_solution : Prop :=
  LoopGT.MaximinShare.Challenges.MmsThreeAgentsGoods.upper (1 / 25)

end LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over25
