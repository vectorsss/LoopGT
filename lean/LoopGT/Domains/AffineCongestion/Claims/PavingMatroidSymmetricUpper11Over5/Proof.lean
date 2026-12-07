module

public import LoopGT.Domains.AffineCongestion.Claims.PavingMatroidSymmetricUpper11Over5
public import LoopGT.Domains.AffineCongestion.Claims.PavingMatroidSymmetricUpper11Over5.Bound

/-!
# Solution `paving_matroid_symmetric_upper_11_over_5`: proof

Every pure Nash equilibrium `A` of a valid symmetric paving matroid game satisfies
`Sum(A) ≤ (11/5) Sum(P)` for every profile `P` (`sumCost_le`, `Bound.lean`), and `11/5 < 17/7`.

The proof combines two inequalities. The first is the deviation of each player to its strategy
in `P`, `Sum(A) ≤ ∑_r y_r f_r(x_r + 1)`. The second is an exchange inequality,
`∑_r (x_r - y_r)⁺ f_r(x_r) ≤ 3 ∑_r (y_r - x_r)⁺ f_r(x_r + 1) + ∑_r x_r (f_r(x_r + 1) - 3/2 f_r(x_r))⁺`,
which holds level by level (`Bound.lean`, `Count.lean`): in a paving matroid a player can exchange
a facility outside its strategy for all but at most one of its facilities (`Matroid.lean`), and the
facilities that a player using an expensive facility `u` cannot exchange for `u` span at most
`r(M) - 1`. With the weights `1` and `2/5`, a facility-by-facility inequality for affine latencies
gives the bound.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.PavingMatroidSymmetricUpper11Over5

open LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric

theorem solution : Stmt_solution := by
  unfold Stmt_solution upper LoopGT.LowersUpperBound LoopGT.NeverExceeds LoopGT.Holds
  refine ⟨by unfold upperBaseline; norm_num, ?_⟩
  rintro G hG ⟨M, hPav, hM⟩ ⟨A, hA, P, hP, hlt⟩
  have := sumCost_le hM hPav hG hA hP
  have hc : ((11 / 5 : ℚ) : ℝ) = 11 / 5 := by norm_num
  rw [hc] at hlt
  linarith

end LoopGT.AffineCongestion.PavingMatroidSymmetricUpper11Over5
