module

public import LoopGT.Domains.AffineCongestion.Claims.MaxCostSeriesParallelSymmetricLower57453Over40000
public import LoopGT.Domains.AffineCongestion.Claims.MaxCostSeriesParallelSymmetricLower57453Over40000.Check
public import LoopGT.Domains.AffineCongestion.Claims.MaxCostSeriesParallelSymmetricLower57453Over40000.Copies

/-!
# Solution `max_cost_series_parallel_symmetric_lower_57453_over_40000`: proof

For every `M`, a game of the class with at least `M` players has a pure Nash equilibrium whose
maximum cost exceeds `57453/40000` times the maximum cost of another profile, so every value
below `57453/40000` is exceeded.

The base network is `top 37 levels` of `Chain.lean`, with `53778` players: the construction of
the solution `max_cost_series_parallel_symmetric_lower_7179_over_5000`, larger. The innermost
edge has latency `x` and `38` players. Going outwards, eight levels add an edge for `8` new
players each, then `24` levels an edge for `7`, `71` for `6`, `225` for `5`, `720` for `4`,
`2361` for `3`, `7966` for `2` and `26062` levels an edge for one new player each. In its
equilibrium `pneTop` every player pays the same cost `cc`; the profile `optTop` sends four
players through the innermost edge, one through the new edge of each level and the other
`16337` over the edge of constant latency `cc`. The kernel checks that the total cost of the
equilibrium exceeds `57453/40000` times that of the profile, in natural numbers
(`Check.lean`).

`Copies.lean` turns the total cost into the maximum cost: `53778` copies of the base network in
series, with the players' roles rotated, so that every player pays the total cost of the base
routing, and then `M + 1` copies of that network in parallel, each with its own `53778` players.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricLower57453Over40000

/-- The loads of the levels minus one, outermost first. -/
def levels : List ℕ :=
  List.replicate 26062 0 ++ List.replicate 7966 1 ++ List.replicate 2361 2 ++
    List.replicate 720 3 ++ List.replicate 225 4 ++ List.replicate 71 5 ++
    List.replicate 24 6 ++ List.replicate 8 7

theorem levels_players : levels.length + 4 + 16337 = np 37 levels + 1 := by decide +kernel

theorem levels_checkI : checkI 37 4 16337 57453 40000 levels = true := by decide +kernel

theorem levels_ratio :
    (57453 / 40000 : ℚ) * (oo 37 4 levels + 16337 * cc 37 levels) <
      ((np 37 levels : ℚ) + 1) * cc 37 levels := by
  have h := ratio_of_checkI (by norm_num) levels_checkI
  push_cast at h
  exact h

theorem solution : Stmt_solution := by
  unfold Stmt_solution Challenges.MaxCostSeriesParallelSymmetric.lower
  intro M
  refine ⟨?_, fun b hb => ?_⟩
  · unfold Challenges.MaxCostSeriesParallelSymmetric.lowerBaseline
    norm_num
  · set rf := pneTop 37 levels
    set ro := (optTop 37 4 levels 16337).cast levels_players
    have hrf : rf.total = ((np 37 levels : ℚ) + 1) * cc 37 levels := total_pneTop 37 levels
    have hro : ro.total = oo 37 4 levels + 16337 * cc 37 levels := by
      rw [Routing.total_cast, total_optTop]
      norm_num
    have he : rf.total ≤ ((np 37 levels : ℚ) + 1) * rf.entry := by
      rw [hrf, entry_pneTop]
    have hO : (0 : ℝ) ≤ (ro.total : ℝ) := by
      rw [hro]
      have h1 := cc_nonneg 37 levels
      have h2 : (0 : ℚ) ≤ oo 37 4 levels := oo_nonneg 37 4 levels
      exact_mod_cast (by positivity : (0 : ℚ) ≤ oo 37 4 levels + 16337 * cc 37 levels)
    have hb' : b * (ro.total : ℝ) < (rf.total : ℝ) := by
      have hk : (((57453 / 40000 : ℚ) * ro.total : ℚ) : ℝ) < (rf.total : ℝ) := by
        rw [hro, hrf]
        exact_mod_cast levels_ratio
      refine lt_of_le_of_lt ?_ hk
      rw [Rat.cast_mul]
      exact mul_le_mul_of_nonneg_right hb.le hO
    obtain ⟨hv, hsp, hM, hex⟩ :=
      maxExceeds_copies (top_nonneg 37 levels) rf ro (ok_pneTop 37 levels) he M b hb'
    exact ⟨_, hv, ⟨hsp, (Nat.le_succ M).trans hM⟩, hex⟩

end LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricLower57453Over40000
