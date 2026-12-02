module

public import LoopGT.Domains.AffineCongestion.Setup

/-!
# Challenge `affine_series_parallel_symmetric`

The question: for symmetric network congestion games in which the facilities are the edges of a
two-terminal series-parallel `(s, t)`-network and the strategies of every player are its
`(s, t)`-paths, with affine latencies `f_e(k) = a_e * k + b_e`, `a_e, b_e ≥ 0`, what is the pure
price of anarchy of the sum social cost, `PoA_SP`?

Here `PoA_SP` is the supremum, over the valid games `G` of the Setup that are series-parallel
network games (`IsSeriesParallelNetworkGame` below), with any number of players, over the pure Nash
equilibria `A` and the pure strategy profiles `P` of `G`, of `Sum(A) / Sum(P)`, stated through
`sumExceeds` of the Setup.

The source of the question and of both published bounds:

  B. Hao and C. Michini, *The price of anarchy in series-parallel network congestion games*,
  Mathematical Programming 203 (2024), pp. 499-529, https://doi.org/10.1007/s10107-022-01803-w
  (cited below as [HM24]). The journal version was not open; the preprint of 30 September 2021,
  https://optimization-online.org/wp-content/uploads/2020/11/8108.pdf, was read, and the
  numbering below is the preprint's.

* lower, `PoA_SP ≥ 27/19`: [HM24], Theorem 2 ("The PoA of series-parallel congestion games with
  affine delays is at least 27/19 - ε, where ε → 0 as N → ∞") and its proof in Section 5. It
  improves the value `15/11` of an instance of D. Fotakis (SAGT 2008), as quoted by [HM24].
* upper, `PoA_SP ≤ 2`: [HM24], Theorem 1 ("Suppose that G is a series-parallel (s, t)-graph and
  that the delay functions are affine. Then the PoA is at most 2."), proved in Sections 3 and 4.
  [HM24], Section 6, conjectures that `2` is not tight.

A solution with the value `c` proves `lower c`, `PoA_SP ≥ c` with `c > 27/19`, or `upper c`,
`PoA_SP ≤ c` with `c < 2`.

## The model of [HM24], Section 2, and how it maps to the Setup

* A network is directed; paths are simple and are "regarded as sequences of edges". An
  `(s, t)`-network is series-parallel if it is a single edge `(s, t)`, or the series or the
  parallel composition of two series-parallel networks. The parallel composition identifies the
  two sources into `s` and the two sinks into `t`; the series composition identifies the sink of
  the first network with the source of the second. Parallel edges arise, for example from the
  parallel composition of two single edges, so the network is a multigraph.
* `IsSeriesParallelPaths E paths` below follows this recursion on the edge set `E` and the set
  `paths` of `(s, t)`-paths, each path written as its set of edges. A single edge `e` has the one path
  `{e}`. In a series composition `G₁ ∘ G₂` the node that joins them is on every `(s, t)`-path, and
  a directed simple path passes it once, so the paths are `p₁ ∪ p₂` with `p₁` a path of `G₁` and
  `p₂` a path of `G₂`. In a parallel composition `G₁` and `G₂` share only `s` and `t`, so a simple
  `(s, t)`-path stays in one of them: the paths are those of `G₁` and those of `G₂`. The edge sets
  of the two parts are disjoint in both compositions, since the networks are composed from their
  union. A simple path does not repeat an edge, and its edges in the order of the path are
  determined by its edge set (follow them from `s`), so a path is its edge set and its cost
  `∑_{e ∈ p} d_e(f_e)` is the cost `c_i` of the Setup.
* The facilities of the game are all the edges of the network (`E = Finset.univ`), and every
  player has the same strategy set, the `(s, t)`-paths: "The strategy set X^i of player i is the
  set P of (s, t)-paths in G. Since all the players have the same origin and destination, their
  strategy sets all coincide with P and the game is called symmetric."
* The delays are `d_e(x) = a_e x + b_e` with `a_e ≥ 0, b_e ≥ 0`, the Setup's latencies and its
  `Valid`. [HM24] has `N` players, `[N] = {1, ..., N}`, the Setup's `numPlayers_pos`; every
  series-parallel network has an `(s, t)`-path, the Setup's `strategies_nonempty`.
* A pure Nash equilibrium is a state at which no player lowers its cost by a unilateral switch
  to another `(s, t)`-path, with a weak inequality, the Setup's `IsPureNash`. The social cost is
  the sum of the players' costs, the Setup's `sumCost`. The PoA is "the maximum ratio
  cost(f) / cost(o) such that o is a social optimum and f is a PNE", the supremum over the class
  that `sumExceeds` states.

Why the worst-case relation is meaningful (`LoopGT.Core`): `sumExceeds G r` gets weaker as `r`
decreases on valid games, since `Sum(P) ≥ 0` there (`a_e, b_e ≥ 0`), so `r' ≤ r` gives
`r' * Sum(P) ≤ r * Sum(P)`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.AffineSeriesParallelSymmetric

/-- `IsSeriesParallelPaths E paths`: some two-terminal series-parallel `(s, t)`-network of [HM24],
Section 2, has the edge set `E` and the set of `(s, t)`-paths `paths`, each path written as its set
of edges. The three cases are the three ways [HM24] builds such a network: a single edge `(s, t)`,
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
([HM24], Section 2): its facilities are the edges of a series-parallel `(s, t)`-network, all of
them, and the strategy set of every player is the set `paths` of the network's `(s, t)`-paths. -/
def IsSeriesParallelNetworkGame (G : Game) : Prop :=
  ∃ paths : Finset (Finset (Fin G.numFacilities)),
    IsSeriesParallelPaths Finset.univ paths ∧ ∀ i, G.strategies i = paths

/-- The published lower bound, `27/19`. [HM24], Theorem 2: "The PoA of series-parallel congestion
games with affine delays is at least 27/19 - ε, where ε → 0 as N → ∞." The proof (Section 5)
builds, for `N` players and parameters `m` and `k`, a series-parallel network with linear delays
(`b_e = 0`), a pure Nash equilibrium flow `f` of cost `1` and a flow `h` with
`cost(h) ≤ 1 + l² √r - r l - √r + r + O(ε)`, `r = m / N`, `l = k / m`; the minimum over `r` and
`l` is `-8/27`, at `r = 4/9` and `l = 1/3`, so `cost(f) / cost(o) ≥ cost(f) / cost(h)` tends to
`27/19`. Every value below `27/19` is thus exceeded by some instance, which is what
`ExceedsInLimit` with `27/19` states. -/
def lowerBaseline : ℝ := 27 / 19

/-- The published upper bound, `2`. [HM24], Theorem 1: "Suppose that G is a series-parallel
(s, t)-graph and that the delay functions are affine. Then the PoA is at most 2." -/
def upperBaseline : ℝ := 2

/-- `c` is a lower bound above `lowerBaseline` ([HM24], Theorem 2) on `PoA_SP`: `c > 27/19`, and
for every `b < c` some valid symmetric network game on a series-parallel network has a pure Nash
equilibrium `A` and a profile `P` with `Sum(A) > b * Sum(P)`. That is, `PoA_SP ≥ c`. -/
def lower (c : Rat) : Prop :=
  LoopGT.RaisesLowerBoundInLimit family IsSeriesParallelNetworkGame sumExceeds (c : ℝ)
    lowerBaseline

/-- `c` is an upper bound below `upperBaseline` ([HM24], Theorem 1) on `PoA_SP`: `c < 2`, and
every valid symmetric network game on a series-parallel network, every pure Nash equilibrium `A`
and every profile `P` of it satisfy `Sum(A) ≤ c * Sum(P)`. That is, `PoA_SP ≤ c`. A valid game of
the class exists, one player on a single edge `(s, t)` with `a_e = b_e = 0`, so this is not
vacuous. -/
def upper (c : Rat) : Prop :=
  LoopGT.LowersUpperBound family IsSeriesParallelNetworkGame sumExceeds (c : ℝ) upperBaseline

end LoopGT.AffineCongestion.Challenges.AffineSeriesParallelSymmetric
