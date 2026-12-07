module

public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper250Over179
public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper250Over179.Main

/-!
# Solution `k_uniform_symmetric_upper_250_over_179`: proof

Every pure Nash equilibrium `A` of a valid symmetric `k`-uniform game satisfies
`Sum(A) ≤ (250/179) Sum(P)` for every profile `P` (`sumCost_le`), and `250/179 < 1.4131`.

The proof is a layer cake over the latency levels `t`. Facility by facility, the gap
`Sum(A) - Sum(P)` is the integral of a step function `e(t)` plus terms that the credits absorb
(`Credit.lean`); every facility carries a credit `κ_f`, with `∑ κ_f = μ Sum(A) - ext + R` and
`μ = 71/250`, spread over the levels by a density. At every level `t`, `e(t)` is below the total
density (`Level.lean`, `Main.lean`): below half the largest threshold and above it this follows
from the swap condition of the equilibrium, and in between from a double counting over the
players above and below the level (`Count.lean`) with level-dependent multipliers (`Pieces.lean`).
So `Sum(A) - Sum(P) ≤ μ Sum(A)`, that is `Sum(A) ≤ Sum(P) / (1 - μ) = (250/179) Sum(P)`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper250Over179

open LoopGT.AffineCongestion.Challenges.KUniformSymmetric

theorem solution : Stmt_solution := by
  unfold Stmt_solution upper LoopGT.LowersUpperBound LoopGT.NeverExceeds LoopGT.Holds
  refine ⟨by unfold upperBaseline; norm_num, ?_⟩
  rintro G hG ⟨k, hk⟩ ⟨A, hA, P, hP, hlt⟩
  have := sumCost_le hk hG hA hP
  have hc : ((250 / 179 : ℚ) : ℝ) = 250 / 179 := by norm_num
  rw [hc] at hlt
  linarith

end LoopGT.AffineCongestion.KUniformSymmetricUpper250Over179
