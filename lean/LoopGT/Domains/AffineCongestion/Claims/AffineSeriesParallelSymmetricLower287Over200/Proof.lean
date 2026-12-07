module

public import LoopGT.Domains.AffineCongestion.Claims.AffineSeriesParallelSymmetricLower287Over200
public import LoopGT.Domains.AffineCongestion.Claims.AffineSeriesParallelSymmetricLower287Over200.Chain

/-!
# Solution `affine_series_parallel_symmetric_lower_287_over_200`: proof

One game of the class has a pure Nash equilibrium whose sum of costs exceeds `287/200` times the
sum of costs of another profile, so every value below `287/200` is exceeded.

The game is `top 10 levels` of `Chain.lean`, with `400` players. The innermost edge has latency
`x` and `11` players. Going outwards, six levels add a new edge for `4` new players each, then
eighteen levels an edge for `3`, fifty-nine levels an edge for `2` and one hundred ninety-three
levels an edge for one new player each. After each level, as many copies as there are players
are composed in series, with the players' roles rotated, so that all players pay the same. The
new edge of a level has the slope that makes a player of the inner network pay, after moving to
it, exactly its cost. Finally an edge of constant latency, equal to the players' cost, is put in
parallel.

In the equilibrium every player pays the same cost `c`, and no player gains by switching
(`Chain.lean`, `ok_pneTop`). The other profile sends two players through the innermost edge, one
through the new edge of each level and the other `122` over the constant edge. The kernel checks
the resulting inequality between rational numbers.

The construction refines the one of B. Hao and C. Michini, *The price of anarchy in
series-parallel network congestion games*, Mathematical Programming 203 (2024), pp. 499-529,
Section 5, which adds one new player per level to a single heavily loaded edge: here the levels
add edges of loads between `1` and `4`, each with an entry cost equal to the players' cost.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.AffineSeriesParallelSymmetricLower287Over200

/-- The loads of the levels minus one, outermost first. -/
def levels : List ℕ :=
  List.replicate 193 0 ++ List.replicate 59 1 ++ List.replicate 18 2 ++ List.replicate 6 3

theorem levels_players : levels.length + 2 + 122 = np 10 levels + 1 := by decide +kernel

theorem levels_ratio :
    (287 / 200 : ℚ) * (oo 10 2 levels + 122 * cc 10 levels) ≤
      ((np 10 levels : ℚ) + 1) * cc 10 levels := by
  decide +kernel

theorem levels_opt_pos : 0 < oo 10 2 levels + 122 * cc 10 levels := by decide +kernel

theorem solution : Stmt_solution := by
  unfold Stmt_solution Challenges.AffineSeriesParallelSymmetric.lower
  refine ⟨?_, fun b hb => ?_⟩
  · unfold Challenges.AffineSeriesParallelSymmetric.lowerBaseline
    norm_num
  · have hO : (0 : ℝ) < ((oo 10 2 levels + 122 * cc 10 levels : ℚ) : ℝ) := by
      exact_mod_cast levels_opt_pos
    have hk : (((287 / 200 : ℚ) * (oo 10 2 levels + 122 * cc 10 levels) : ℚ) : ℝ) ≤
        ((((np 10 levels : ℚ) + 1) * cc 10 levels : ℚ) : ℝ) := by
      exact_mod_cast levels_ratio
    have hlt : b * ((oo 10 2 levels + 122 * cc 10 levels : ℚ) : ℝ) <
        ((((np 10 levels : ℚ) + 1) * cc 10 levels : ℚ) : ℝ) := by
      refine lt_of_lt_of_le ?_ hk
      rw [Rat.cast_mul]
      exact mul_lt_mul_of_pos_right hb hO
    obtain ⟨hv, hsp, hex⟩ :=
      sumExceeds_top 10 2 levels 122 levels_players b (by exact_mod_cast hlt)
    exact ⟨_, hv, hsp, hex⟩

end LoopGT.AffineCongestion.AffineSeriesParallelSymmetricLower287Over200
