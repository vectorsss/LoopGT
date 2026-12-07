module

public import LoopGT.Domains.AffineCongestion.Setup

/-!
# Challenge `max_cost_series_parallel_symmetric`

The question: for the symmetric network congestion games in which the facilities are the edges of
a two-terminal series-parallel `(s, t)`-network and the strategies of every player are its
`(s, t)`-paths, with affine latencies `f_e(k) = a_e * k + b_e`, `a_e, b_e ≥ 0`, what is the pure
price of anarchy of the maximum social cost, as a function of the number `N` of players and in
the limit `N → ∞`?

Write `PoA(N)` for the supremum, over the valid games `G` of the Setup with `N` players that are
series-parallel network games (`IsSeriesParallelNetworkGame` below), over the pure Nash equilibria
`A` and the pure strategy profiles `P` of `G`, of `Max(A) / Max(P)`, stated through `maxExceeds`
of the Setup. This challenge asks for its value in the limit, `limsup_{N → ∞} PoA(N)`: the
second part of the question. The sequence `PoA(N)` is not known to converge, so the limit is read
as the upper limit; both sides below are about it.

## What the challenge does not state

The first part of the question, `PoA(N)` as a function of `N`, has no single value, and no
published bound on it depends on `N` in a way that a rational parameter could improve: the
published lower bound is a limit (below), and the published upper bound, `5/2`, is the same for
every `N`. So the challenge states the limit alone. `PoA(1) = 1` (a lone player's equilibrium path
is a cheapest path); the target `playersInLimit` of the calibration states it.

## Sources

* [HM21] B. Hao and C. Michini, *Inefficiency of pure Nash equilibria in series-parallel network
  congestion games*, preprint, Optimization Online, November 2021,
  https://optimization-online.org/2021/11/8685/, read in
  https://optimization-online.org/wp-content/uploads/2021/11/8685-1.pdf. Its later version,
  *Inefficiency of pure Nash equilibria in network congestion games: the impact of symmetry and
  graph structure*, ACM Transactions on Economics and Computation 12(3) (2024),
  https://doi.org/10.1145/3665590, was read in the manuscript of February 2023 on Optimization
  Online, where the same results are Theorems 1.4 and 1.5.
* [HM24] B. Hao and C. Michini, *The price of anarchy in series-parallel network congestion
  games*, Mathematical Programming 203 (2024), pp. 499-529,
  https://doi.org/10.1007/s10107-022-01803-w, read in the preprint of 30 September 2021,
  https://optimization-online.org/wp-content/uploads/2020/11/8108.pdf, whose numbering is used.
* [CK05] G. Christodoulou and E. Koutsoupias, *The price of anarchy of finite congestion games*,
  STOC 2005, pp. 67-73, https://doi.org/10.1145/1060590.1060600.

The published bounds on `limsup_{N → ∞} PoA(N)`:

* lower, `≥ 27/19`: [HM21], Theorem 4 ("For classes of networks whose structure is preserved by
  series compositions, the worst-case PoA with respect to the maximum social cost of a symmetric
  (unweighted) network congestion game is at least the worst-case PoA with respect to the total
  social cost"), with [HM24], Theorem 2 ("The PoA of series-parallel congestion games with affine
  delays is at least 27/19 - ε, where ε → 0 as N → ∞"). The proof of Theorem 4 composes in series
  `N` copies of the network of an `N`-player game with an equilibrium `P_f` and a profile `P_o`,
  and lets player `i` take, in the copy `j`, the path of player `i + j - 1 (mod N)`: every player
  then costs `tot(P_f)` at the new equilibrium and `tot(P_o)` at the new profile, so the ratio of
  the maximum costs equals that of the total costs, with the same `N` players and delays. A series
  composition of series-parallel networks is series-parallel. So for every `b < 27/19` and every
  `M`, a valid game of the class with at least `M` players exceeds `b`.
* upper, `≤ 5/2`: [CK05], Theorem 7 ("The pure price of anarchy of symmetric linear congestion
  games for the maximum social cost is at most 5/2"; Theorem 6 of the authors' version,
  https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf), for every `N`, with the latencies
  `a_e k + b_e`, `a_e, b_e ≥ 0`, of the Setup. It is the sealed calibration target
  `Stmt_symmetricMaxUpperBound` of the Setup. A series-parallel network game is symmetric. No
  smaller published bound specific to series-parallel networks was found: [HM21], Theorem 3,
  gives `z(D) y(D)`, which is `2 * 3 = 6` for affine delays by its definitions (1) and (3).

A solution with the value `c` proves `lower c`, `limsup PoA(N) ≥ c` with `c > 27/19`, or
`upper c`, `PoA(N) ≤ c` for all large `N` with `c < 5/2`.

## The model of [HM21], Section 2, and how it maps to the Setup

* An `(s, t)`-network is directed; paths are simple and "regarded as sequences of edges". It is
  series-parallel "if it consists of either a single edge (s, t) or of two series-parallel
  networks composed either in series or in parallel". The parallel composition identifies the two
  sources into `s` and the two sinks into `t`, so two single edges give two parallel edges from
  `s` to `t`: the network is a multigraph.
* `IsSeriesParallelPaths E paths` follows this recursion on the edge set `E` and the set `paths`
  of `(s, t)`-paths, each path written as its set of edges. A single edge `e` has the one path
  `{e}`. In a series composition every `(s, t)`-path passes the joining node once, so the paths
  are `p₁ ∪ p₂` with `p₁` a path of the first network and `p₂` one of the second. In a parallel
  composition a simple `(s, t)`-path stays in one part. The edge sets of the parts are disjoint,
  since the networks are composed from their union. A simple path is determined by its edge set
  (follow its edges from `s`), so a path is its edge set, and its cost `∑_{e ∈ p} d_e(f_e)` is
  the cost `c_i` of the Setup. The definition is the one of the sealed challenge
  `affine_series_parallel_symmetric`, written again here, since a challenge imports nothing but
  the Setup, the Core and libraries.
* The facilities are the edges `e ∈ E` of the network, all of them (`E = Finset.univ`), one
  facility per edge, each with its own delay `d_e`. Every player has the same strategy set: "The
  strategy set X^i of player i is the set P of (s, t)-paths in G. Since all the players have the
  same origin and destination, their strategy sets all coincide with P and the game is called
  symmetric."
* The delays are nondecreasing and nonnegative in [HM21]; this question takes the affine ones of
  [HM24], `d_e(x) = a_e x + b_e` with `a_e, b_e ≥ 0`, the Setup's latencies and its `Valid`. A
  game has `N` players, `[N] = {1, ..., N}`, the Setup's `numPlayers_pos`; every series-parallel
  network has an `(s, t)`-path, the Setup's `strategies_nonempty`.
* A pure Nash equilibrium is a state at which no player lowers its cost by a unilateral switch to
  another `(s, t)`-path, with a weak inequality, the Setup's `IsPureNash`. The maximum cost of a
  state is `max(P) = max_{i ∈ [N]} cost_{f(P)}(p^i)`, the Setup's `maxCost`. The PoA is "the
  maximum ratio max(P_f)/max(P_o) such that P_o is a social optimum state and P_f is a PNE", at the
  "worst" PNE: the supremum that `maxExceeds` states.
* The number of players: `limsup_{N → ∞} PoA(N) ≥ c` says that for every `M` and every `b < c`
  some game with at least `M` players exceeds `b` (`lower`); `PoA(N) ≤ c` for all large `N` says
  that for some `M` no game with at least `M` players exceeds `c` (`upper`). The latter implies
  `limsup PoA(N) ≤ c`, and `limsup PoA(N) < c` implies it, so the two sides meet at the upper
  limit.

Why the worst-case relation is meaningful (`LoopGT.Core`): `maxExceeds G r` gets weaker as `r`
decreases on valid games, since `Max(P) ≥ 0` there (`a_e, b_e ≥ 0`, and a valid game has a
player), so `r' ≤ r` gives `r' * Max(P) ≤ r * Max(P)`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric

/-- `IsSeriesParallelPaths E paths`: some two-terminal series-parallel `(s, t)`-network of [HM21],
Section 2, has the edge set `E` and the set of `(s, t)`-paths `paths`, each path written as its set
of edges. The three cases are the three ways [HM21] builds such a network: a single edge `(s, t)`,
whose one path is `{e}`; the series composition of two networks with disjoint edge sets, whose
paths are `p₁ ∪ p₂` for a path `p₁` of the first and a path `p₂` of the second; and their parallel
composition, whose paths are those of the first and those of the second. -/
inductive IsSeriesParallelPaths {α : Type} [DecidableEq α] : Finset α → Finset (Finset α) → Prop
  /-- A single edge `e = (s, t)`: edge set `{e}`, one path `{e}`. -/
  | edge (e : α) : IsSeriesParallelPaths {e} {{e}}
  /-- The series composition `G₁ ∘ G₂`: the sink of `G₁` is identified with the source of `G₂`;
  every `(s, t)`-path is a path of `G₁` followed by a path of `G₂`. -/
  | series {E₁ E₂ : Finset α} {paths₁ paths₂ : Finset (Finset α)} :
      IsSeriesParallelPaths E₁ paths₁ → IsSeriesParallelPaths E₂ paths₂ → Disjoint E₁ E₂ →
      IsSeriesParallelPaths (E₁ ∪ E₂) (Finset.image₂ (· ∪ ·) paths₁ paths₂)
  /-- The parallel composition: the two sources are identified into `s` and the two sinks into
  `t`; every `(s, t)`-path is a path of `G₁` or a path of `G₂`. -/
  | parallel {E₁ E₂ : Finset α} {paths₁ paths₂ : Finset (Finset α)} :
      IsSeriesParallelPaths E₁ paths₁ → IsSeriesParallelPaths E₂ paths₂ → Disjoint E₁ E₂ →
      IsSeriesParallelPaths (E₁ ∪ E₂) (paths₁ ∪ paths₂)

/-- `G` is a symmetric network congestion game on a two-terminal series-parallel network
([HM21], Section 2): its facilities are the edges of a series-parallel `(s, t)`-network, all of
them, and the strategy set of every player is the set `paths` of the network's `(s, t)`-paths. -/
def IsSeriesParallelNetworkGame (G : Game) : Prop :=
  ∃ paths : Finset (Finset (Fin G.numFacilities)),
    IsSeriesParallelPaths Finset.univ paths ∧ ∀ i, G.strategies i = paths

/-- The games of the class with at least `M` players: series-parallel network games with
`numPlayers ≥ M`. A statement over these games for every `M`, or for some `M`, is a statement
about the limit `N → ∞`. -/
def seriesParallelWithAtLeast (M : ℕ) (G : Game) : Prop :=
  IsSeriesParallelNetworkGame G ∧ M ≤ G.numPlayers

/-- The published lower bound on `limsup_{N → ∞} PoA(N)`, `27/19`. [HM21], Theorem 4, and its
proof (Section 4): from an `N`-player symmetric game on a network `G` with a pure Nash equilibrium
`P_f` and a profile `P_o`, the series composition of `N` copies of `G` gives an `N`-player game,
on a series-parallel network if `G` is one, with a pure Nash equilibrium `P_f'` and a profile
`P_o'` such that `max(P_f') / max(P_o') = tot(P_f) / tot(P_o)`. [HM24], Theorem 2: "The PoA of
series-parallel congestion games with affine delays is at least 27/19 - ε, where ε → 0 as
N → ∞", for the total cost. Together: for every `b < 27/19` and every `M`, some valid
series-parallel network game with at least `M` players has a pure Nash equilibrium `A` and a
profile `P` with `Max(A) > b * Max(P)`, which is `lower` with `27/19` without the strict
improvement. -/
def lowerBaseline : ℝ := 27 / 19

/-- The published upper bound on `PoA(N)` for every `N`, and so on its upper limit, `5/2`. [CK05],
Theorem 7: "The pure price of anarchy of symmetric linear congestion games for the maximum social
cost is at most 5/2"; a series-parallel network game is symmetric. -/
def upperBaseline : ℝ := 5 / 2

/-- `c` is a lower bound above `lowerBaseline` ([HM21], Theorem 4, with [HM24], Theorem 2) on
`limsup_{N → ∞} PoA(N)`: `c > 27/19`, and for every `M` and every `b < c`, some valid
series-parallel network game with at least `M` players has a pure Nash equilibrium `A` and a
profile `P` with `Max(A) > b * Max(P)`. That is, `sup_{N ≥ M} PoA(N) ≥ c` for every `M`. -/
def lower (c : Rat) : Prop :=
  ∀ M : ℕ, LoopGT.RaisesLowerBoundInLimit family (seriesParallelWithAtLeast M) maxExceeds
    (c : ℝ) lowerBaseline

/-- `c` is an upper bound below `upperBaseline` ([CK05], Theorem 7) on `PoA(N)` for all large
`N`: `c < 5/2`, and for some `M`, every valid series-parallel network game with at least `M`
players, every pure Nash equilibrium `A` and every profile `P` of it satisfy
`Max(A) ≤ c * Max(P)`. That is, `PoA(N) ≤ c` for every `N ≥ M`, so `limsup PoA(N) ≤ c`.

The conjunct `Witness family (seriesParallelWithAtLeast M)`, for the same `M`, says that a valid
game of the class with at least `M` players exists, so that the bound is not vacuous (`AGENTS.md`,
rule 2). It is stated under the binder of `M`, since a guard written outside it could not name
that `M`. It holds for every `M` (the target `playersInLimit` of the calibration), so it does not
change what `upper` means. -/
def upper (c : Rat) : Prop :=
  ∃ M : ℕ, LoopGT.Witness family (seriesParallelWithAtLeast M) ∧
    LoopGT.LowersUpperBound family (seriesParallelWithAtLeast M) maxExceeds (c : ℝ)
      upperBaseline

end LoopGT.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric
