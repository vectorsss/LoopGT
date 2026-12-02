module

public import LoopGT.Domains.AffineCongestion.Setup

/-!
# Challenge `max_cost_symmetric_n_players`

The question: for the valid symmetric games of the Setup with exactly `N` players, what is the
pure price of anarchy of the maximum social cost, `PoA(N)`, as a function of `N`?

Here `PoA(N)` is the supremum, over the valid symmetric games `G` with `N` players, the pure Nash
equilibria `A` and the pure strategy profiles `P` of `G`, of `Max(A) / Max(P)`, stated through
`maxExceeds` of the Setup.

Published bounds, from

  G. Christodoulou and E. Koutsoupias, *The price of anarchy of finite congestion games*,
  STOC 2005, pp. 67-73, https://doi.org/10.1145/1060590.1060600 (cited below as [CK05]):

* lower, `PoA(N) ≥ (5N + 1) / (2N + 2)`: [CK05], Theorem 8 and its proof (page 71); the
  construction needs `N ≥ 3`;
* upper, `PoA(N) ≤ 5/2` for every `N`: [CK05], Theorem 7 (page 71).

[CK05], Table 1, lists the symmetric maximum case as the range `(5N + 1)/(2N + 2) ··· 5/2`. The
authors' version, https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf, numbers the upper bound
Theorem 6, has no counterpart of Theorem 8, and adds after the proof of its Theorem 6: "In fact,
the exact price of anarchy is (5N + 1)/(2N + 2), something less than 5/2, but we leave the details
for the full version of this work." No proof of that remark was found; for `N = 1` it is false,
since a one-player game has ratio `1`.

Both bounds have the form `(5N + c) / (2N + 2) = 5/2 - (5 - c) / (2N + 2)`: `c = 1` for the lower
bound and `c = 5` for the upper bound, at every `N`. A solution with the value `c` proves, for
every `N ≥ 3` at once, a bound of this form with a `c` strictly between the published ones:
`lower c` says that `PoA(N) ≥ (5N + c) / (2N + 2)` for every `N ≥ 3`, with `c > 1`, and `upper c`
says that `PoA(N) ≤ (5N + c) / (2N + 2)` for every `N ≥ 3`, with `c < 5`. Both `lower c` and
`upper c` hold exactly when `PoA(N) = (5N + c) / (2N + 2)` for every `N ≥ 3`; the remark of the
authors' version is the case `c = 1` of `upper`.

The challenge is about `N ≥ 3`, the range in which [CK05] gives both bounds. `N = 1` is settled
(ratio `1`). For `N = 2` the lower bound of Theorem 8 is not available; the authors' version
states its Theorem 3, `(5N - 2) / (2N + 1)`, "for both the maximum and the average social cost"
(the proceedings' Theorem 4 names only the average), which gives `8/5` at `N = 2` and is below
`(5N + 1) / (2N + 2)` for every `N ≥ 3`.

Why the worst-case relation is meaningful (`LoopGT.Core`): `symMaxExceeds G r` gets weaker as `r`
decreases. The threshold `(5n + r) / (2n + 2)` increases with `r`, since `2n + 2 > 0`, and on a
valid game `maxExceeds G t` gets weaker as `t` decreases, since `Max(P) ≥ 0` there
(`a_e, b_e ≥ 0`), so `t' ≤ t` gives `t' * Max(P) ≤ t * Max(P)`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.MaxCostSymmetricNPlayers

/-- The published lower bound, `c = 1`, that is `PoA(N) ≥ (5N + 1) / (2N + 2)`. [CK05], Theorem 8
(proceedings only; the authors' version has no counterpart): "There are instances of symmetric congestion games
for which the price of anarchy is (5N+1)/(2N+2), for maximum social cost." The proof builds a game
with `N` players, a pure Nash equilibrium `A` and a profile `P` with `c_1(A) / c_j(P) =
(5N + 1) / (2N + 2)`, from `α_1` and `α_2` with `(N - 2)(N + 5)/2 · α_2 = (N - 3) α_1`, which with a
positive optimal cost needs `N ≥ 3` (`domains/affine_congestion/findings.md`). The sealed
calibration target `Stmt_symmetricMaxLowerBound` states and proves it for every `N ≥ 3`. -/
def lowerBaseline : ℝ := 1

/-- The published upper bound, `c = 5`, that is `PoA(N) ≤ (5N + 5) / (2N + 2) = 5/2`. [CK05],
Theorem 7 (Theorem 6 of the authors' version): "The pure price of anarchy of symmetric linear
congestion games for the maximum social cost is at most 5/2", for every number of players `N`.
The sealed calibration target `Stmt_symmetricMaxUpperBound` states and proves it with affine
latencies. -/
def upperBaseline : ℝ := 5

/-- The game `G`, with `n` players, has a value above `(5n + r) / (2n + 2)` for the maximum social
cost: some pure Nash equilibrium `A` and some pure strategy profile `P` of `G` satisfy
`Max(A) > (5n + r) / (2n + 2) * Max(P)`. -/
def symMaxExceeds (G : Game) (r : ℝ) : Prop :=
  maxExceeds G ((5 * (G.numPlayers : ℝ) + r) / (2 * (G.numPlayers : ℝ) + 2))

/-- `c` is a lower bound above `lowerBaseline` ([CK05], Theorem 8) on `PoA(N)` in the form
`(5N + c) / (2N + 2)`: `c > 1`, and for every number of players `N ≥ 3` and every `b < c`, some
valid symmetric game with `N` players has a pure Nash equilibrium `A` and a profile `P` with
`Max(A) > (5N + b) / (2N + 2) * Max(P)`. That is, `PoA(N) ≥ (5N + c) / (2N + 2)` for every
`N ≥ 3`. -/
def lower (c : Rat) : Prop :=
  ∀ N : ℕ, 3 ≤ N →
    LoopGT.RaisesLowerBoundInLimit family (fun G => G.IsSymmetric ∧ G.numPlayers = N)
      symMaxExceeds (c : ℝ) lowerBaseline

/-- `c` is an upper bound below `upperBaseline` ([CK05], Theorem 7) on `PoA(N)` in the form
`(5N + c) / (2N + 2)`: `c < 5`, and every valid symmetric game with `n ≥ 3` players, every pure
Nash equilibrium `A` and every profile `P` satisfy `Max(A) ≤ (5n + c) / (2n + 2) * Max(P)`. That
is, `PoA(N) ≤ (5N + c) / (2N + 2)` for every `N ≥ 3`. Valid symmetric games with `3` players exist
(`Stmt_symmetricMaxLowerBound`), so this is not vacuous. -/
def upper (c : Rat) : Prop :=
  LoopGT.LowersUpperBound family (fun G => G.IsSymmetric ∧ 3 ≤ G.numPlayers) symMaxExceeds
    (c : ℝ) upperBaseline

end LoopGT.AffineCongestion.Challenges.MaxCostSymmetricNPlayers
