module

public import LoopGT.Domains.AffineCongestion.Setup

/-!
# Challenge `max_cost_sqrt_constant`

The question: over the valid games of the Setup with `N` players, the pure price of anarchy of
the maximum social cost, `PoA(N)`, is `Θ(√N)`. What is the constant `c` with
`PoA(N) = (c + o(1)) * √N`?

Here `PoA(N)` is the supremum, over the valid games `G` with `N` players, the pure Nash
equilibria `A` and the pure strategy profiles `P` of `G`, of `Max(A) / Max(P)`, stated through
`maxExceeds` of the Setup. The two sides together pin `c` down: `lower c` says that
`PoA(N) ≥ c * √N - o(√N)` for every `N ≥ 1` (so `liminf PoA(N) / √N ≥ c`), and `upper c` says
that `PoA(N) ≤ c * √N + o(√N)` (so `limsup PoA(N) / √N ≤ c`). Both `lower c` and `upper c` hold
exactly when `PoA(N) = (c + o(1)) * √N`.

The error term is a function `g : ℕ → ℝ` with `g N / √N → 0`, chosen by the solution, of any
sign. It is outside the predicate of `LoopGT.Core`, as the constant `C` of the calibration target
`Stmt_maxUpperBound` is, so that a solution may prove an exact asymptotic constant with an error
term of any order below `√N`.

Published bounds, from

  G. Christodoulou and E. Koutsoupias, *The price of anarchy of finite congestion games*,
  STOC 2005, pp. 67-73, https://doi.org/10.1145/1060590.1060600 (cited below as [CK05]):

* lower, `c ≥ 1`: [CK05], Theorem 6 and its proof, a game with `N = k^2 - k + 1` players and ratio
  exactly `k`, with `k / √(k^2 - k + 1) → 1`;
* upper, `c ≤ √(5/2)`: [CK05], Theorem 5 and its proof, `Max(A) ≤ (1 + √(5N/2)) * Max(P)` for
  every pure Nash equilibrium `A` and every pure strategy profile `P`.

The theorem numbers are those of the proceedings version. The authors' full version,
https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf, numbers the same results Theorem 4
(upper) and Theorem 5 (lower).

Why the worst-case relation is meaningful (`LoopGT.Core`): `scaledMaxExceeds g G r` gets weaker
as `r` decreases. The threshold `r * √n + g n` decreases with `r`, and on a valid game
`maxExceeds G t` gets weaker as `t` decreases, since `Max(P) ≥ 0` there (`a_e, b_e ≥ 0`), so
`t' ≤ t` gives `t' * Max(P) ≤ t * Max(P)`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.MaxCostSqrtConstant

/-- The published lower bound on the constant `c`: `1`. [CK05], Theorem 6 (Theorem 5 of the
authors' full version): for every integer `k ≥ 2` a linear congestion game with
`N = k^2 - k + 1` players has a pure Nash equilibrium `A` and a profile `P` with
`Max(A) = k * Max(P)`, and the proof notes that `k = √N + O(1)`, so `PoA(N) ≥ (1 - o(1)) * √N`
along these `N`. -/
def lowerBaseline : ℝ := 1

/-- The published upper bound on the constant `c`: `√(5/2)`. [CK05], Theorem 5 (Theorem 4 of the
authors' full version), states `PoA(N) = O(√N)`; its proof ends with
`c_1(A) ≤ (1 + √(5N/2)) * Max(P)` for every pure Nash equilibrium `A` and every profile `P`, so
`PoA(N) ≤ √(5/2) * √N + 1`. The proceedings (page 70) and the authors' version both print this
last line as `c_1(A) ≤ (1 + √(5/2 N)) Max(P)`; it follows from the line before it,
`c_1(A) ≤ c_1(P) + √(5/2 * |P_1| * ∑_i c_i(P))`, with `|P_1| ≤ c_1(P) ≤ Max(P)` and
`∑_i c_i(P) ≤ N * Max(P)`. -/
def upperBaseline : ℝ := Real.sqrt (5 / 2)

/-- The game `G`, with `n` players, has a value above `r * √n + g n` for the maximum social cost:
some pure Nash equilibrium `A` and some pure strategy profile `P` of `G` satisfy
`Max(A) > (r * √n + g n) * Max(P)`. -/
def scaledMaxExceeds (g : ℕ → ℝ) (G : Game) (r : ℝ) : Prop :=
  maxExceeds G (r * Real.sqrt G.numPlayers + g G.numPlayers)

/-- `g` is `o(√N)`: `g N / √N → 0` as `N → ∞`. -/
def IsLittleOSqrt (g : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => g N / Real.sqrt N) Filter.atTop (nhds 0)

/-- `c` is a lower bound above `lowerBaseline` ([CK05], Theorem 6) on the constant `c` of
`PoA(N) = (c + o(1)) * √N`: `c > 1`, and some `g = o(√N)` satisfies, for every number of players
`N ≥ 1` and every `b < c`, that some valid game with `N` players has a pure Nash equilibrium `A`
and a profile `P` with `Max(A) > (b * √N + g N) * Max(P)`. That is,
`PoA(N) ≥ c * √N + g N` for every `N ≥ 1`, so `liminf PoA(N) / √N ≥ c`. -/
def lower (c : Rat) : Prop :=
  ∃ g : ℕ → ℝ, IsLittleOSqrt g ∧
    ∀ N : ℕ, 1 ≤ N →
      LoopGT.RaisesLowerBoundInLimit family (fun G => G.numPlayers = N) (scaledMaxExceeds g)
        (c : ℝ) lowerBaseline

/-- `c` is an upper bound below `upperBaseline` ([CK05], Theorem 5) on the constant `c` of
`PoA(N) = (c + o(1)) * √N`: `c < √(5/2)`, and some `g = o(√N)` satisfies, for every valid game
with `n` players, every pure Nash equilibrium `A` and every profile `P`, that
`Max(A) ≤ (c * √n + g n) * Max(P)`. That is, `PoA(N) ≤ c * √N + g N` for every `N`, so
`limsup PoA(N) / √N ≤ c`. Valid games exist (`Stmt_nonempty`), so this is not vacuous. -/
def upper (c : Rat) : Prop :=
  ∃ g : ℕ → ℝ, IsLittleOSqrt g ∧
    LoopGT.LowersUpperBound family (fun _ => True) (scaledMaxExceeds g) (c : ℝ) upperBaseline

end LoopGT.AffineCongestion.Challenges.MaxCostSqrtConstant
