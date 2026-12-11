module

public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper1072741752Over793515661
public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper1072741752Over793515661.Main

/-!
# Solution `k_uniform_symmetric_upper_1072741752_over_793515661`: proof

Every pure Nash equilibrium `A` of a valid symmetric `k`-uniform game satisfies
`Sum(A) ≤ lowerBaseline * Sum(P)` for every profile `P` (`sumCost_le`): the published lower bound
of the challenge is also an upper bound, for every number of players and every `k`. The number
`lowerBaseline` is a supremum, and the solution is a rational number above it by less than
`3 * 10⁻¹⁹` (`lowerBaseline_le`). As a consequence, no `c` solves the side `lower` of the challenge
(`not_lower`).

The proof bounds the gap `Sum(A) - Sum(P)` facility by facility (`Credit.lean`) by a credit, whose
sum is `μ Sum(A)` with `μ = 1 - 1 / lowerBaseline` up to terms that cancel, plus two quantities
that sum to at most `0` over the facilities: a multiple `M / 2 + Λ` of `x - y`, where `M` is the
largest threshold of a player, and the facility's term in a double count over the players above and
below a level `t` (`Count.lean`), integrated over `M / 2 ≤ t ≤ M` with the weight
`min(μ, K / r(t))`, where `r(t)` is the ratio of the numbers of the two groups (`Weight.lean`,
`Main.lean`). The inequality of an overloaded facility comes down to polynomial inequalities
(`Corner.lean`). The tight one is `2 δ⁴ - (3 - μ) δ² + 2 μ δ + 2 μ ≥ 0`, and the least `μ` for
which it holds is exactly the one above (`Value.lean`).
So `Sum(A) - Sum(P) ≤ μ Sum(A)`, that is `Sum(A) ≤ Sum(P) / (1 - μ) = lowerBaseline * Sum(P)`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661

open LoopGT.AffineCongestion.Challenges.KUniformSymmetric

theorem solution : Stmt_solution := by
  unfold Stmt_solution upper LoopGT.LowersUpperBound LoopGT.NeverExceeds LoopGT.Holds
  refine ⟨by unfold upperBaseline; norm_num, ?_⟩
  rintro G hG ⟨k, hk⟩ ⟨A, hA, P, hP, hlt⟩
  have h := sumCost_le hk hG hA hP
  have hc : ((1072741752 / 793515661 : ℚ) : ℝ) = cc := by unfold cc; norm_num
  rw [hc] at hlt
  have := mul_le_mul_of_nonneg_right lowerBaseline_le (G.sumCost_nonneg hG P)
  linarith

/-- No valid symmetric `k`-uniform game exceeds the published lower bound. -/
theorem neverExceeds_lowerBaseline :
    LoopGT.NeverExceeds family IsKUniformGame sumExceeds lowerBaseline := by
  rintro G hG ⟨k, hk⟩ ⟨A, hA, P, hP, hlt⟩
  exact absurd hlt (not_lt.2 (sumCost_le hk hG hA hP))

/-- No value solves the side `lower` of the challenge: the published lower bound is the price of
anarchy of the class. -/
theorem not_lower (c : Rat) : ¬ lower c := by
  rintro ⟨hc, h⟩
  obtain ⟨G, hG, hk, hx⟩ := h lowerBaseline hc
  exact neverExceeds_lowerBaseline G hG hk hx

end LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661
