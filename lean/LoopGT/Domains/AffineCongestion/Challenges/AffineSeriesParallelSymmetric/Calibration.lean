module

public import LoopGT.Domains.AffineCongestion.Challenges.AffineSeriesParallelSymmetric

/-!
# Calibration of the challenge `affine_series_parallel_symmetric`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/affine_congestion/challenges/affine_series_parallel_symmetric/calibration.json` lists
names one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only, from the challenge, the Setup, the Core
and libraries.

The source of the cited instance is

  B. Hao and C. Michini, *The price of anarchy in series-parallel network congestion games*,
  Mathematical Programming 203 (2024), pp. 499-529, https://doi.org/10.1007/s10107-022-01803-w,
  read in the preprint of 30 September 2021,
  https://optimization-online.org/wp-content/uploads/2020/11/8108.pdf (cited below as [HM24]).

## The instances

All latencies below are `f_e(k) = a_e k + b_e` with the given `a_e = slope e`,
`b_e = intercept e`; every instance is valid (`Game.Valid`). Players and facilities are indexed
from `0`.

* `fotakis`: the game of [HM24], Example 1 and Fig. 1, due to Fotakis. Three players, seven
  facilities: the edges `e1, ..., e7` of Fig. 1(a) are the facilities `0, ..., 6`. The network is
  `((e1 ‖ e4) ∘ (e2 ‖ e5) ∘ (e3 ‖ e6)) ‖ e7`, with `d_e(x) = x` on `e1, ..., e6` and
  `d_{e7}(x) = 5x`. Its `(s, t)`-paths are the nine sets `{a, b, c}` with `a ∈ {0, 3}`,
  `b ∈ {1, 4}`, `c ∈ {2, 5}`, and `{6}`, and they are every player's strategies.
  `fotakisA = ({0, 1, 5}, {0, 4, 2}, {3, 1, 2})` is the PNE of Fig. 1(b), the paths `p1, p2, p3`
  of Example 1, with every cost `5` and `Sum = 15`. `fotakisO = ({0, 1, 2}, {3, 4, 5}, {6})` is
  the optimum `o` of Example 1, reached "by deviating one unit of flow from the path
  `(s, e1, u, e2, v, e3, t)` to the path `(s, e7, t)`", with costs `(3, 3, 5)` and `Sum = 11`.
  [HM24] gives the PoA `15/11` of this game.
* `twoLink`: two players, two parallel facilities, `f_0(k) = k`, `f_1(k) = 2`, strategies
  `{{0}, {1}}` for both, the parallel composition of two single edges. Its four profiles have
  `Sum` `4` (`({0},{0})`, a PNE), `3` (`({0},{1})` and `({1},{0})`, PNE) and `4` (`({1},{1})`, not
  a PNE), so its value is `4/3`; every profile has `Max = 2`, so its value for the maximum cost is
  `1`. No profile is a strict equilibrium.
* `wheatstone`: one player, five facilities `0 = (s,u)`, `1 = (s,v)`, `2 = (u,v)`, `3 = (u,t)`,
  `4 = (v,t)`, `f_e(k) = k`, strategies the `(s, t)`-paths `{{0, 3}, {1, 4}, {0, 2, 4}}` of the
  Wheatstone (Braess) network, which is acyclic but not series-parallel.
* `subPaths`: one player, four facilities, `f_e(k) = k`, strategies `{{0, 2}, {0, 3}, {1, 2}}`:
  three of the four paths of `squarePaths`.
* `squarePaths`: one player, four facilities, `f_e(k) = k`, strategies
  `{{0, 2}, {0, 3}, {1, 2}, {1, 3}}`: the paths of `(0 ‖ 1) ∘ (2 ‖ 3)`.
* `asymmetric`: two players, two facilities, `f_e(k) = k`, strategies `{{0}, {1}}` for player `0`
  and `{{0}}` for player `1`.
* `chain`: one player, two facilities, `f_e(k) = k`, strategies `{{0}, {1}, {0, 1}}`: the series
  composition of `{{0}, {1}}` with itself without making the edge sets disjoint.

## Misreadings

Each `distinguish` target rules out the misreading that its `note` names, numbered as in the list
of misreadings given for this challenge. A fact about the class of the challenge is stated through
its own condition, `IsSeriesParallelNetworkGame`, or its own inductive predicate,
`IsSeriesParallelPaths`, never by writing the condition again, so that a change to the challenge's
definitions changes the target too.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.AffineSeriesParallelSymmetric.Calibration

open LoopGT.AffineCongestion

/-- The `(s, t)`-paths of the network of [HM24], Fig. 1(a), each as its set of edges, with the
edges `e1, ..., e7` numbered `0, ..., 6`: `{a, b, c}` with `a ∈ {0, 3}`, `b ∈ {1, 4}`,
`c ∈ {2, 5}`, and `{6}`. -/
abbrev fotakisPaths : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 1, 5}, {0, 4, 2}, {0, 4, 5}, {3, 1, 2}, {3, 1, 5}, {3, 4, 2}, {3, 4, 5}, {6}}

/-- The game of [HM24], Example 1 and Fig. 1: three players, the paths `fotakisPaths` as every
player's strategies, `d_e(x) = x` on the facilities `0, ..., 5` and `d_6(x) = 5x`. -/
abbrev fotakis : Game where
  numPlayers := 3
  numFacilities := 7
  strategies := fun _ => fotakisPaths
  slope := ![1, 1, 1, 1, 1, 1, 5]
  intercept := fun _ => 0

/-- The PNE of [HM24], Fig. 1(b): `p1 = (e1, e2, e6)`, `p2 = (e1, e5, e3)`,
`p3 = (e4, e2, e3)`. -/
abbrev fotakisA : fotakis.Profile := ![{0, 1, 5}, {0, 4, 2}, {3, 1, 2}]

/-- The social optimum of [HM24], Example 1: `(e1, e2, e3)`, `(e4, e5, e6)`, `(e7)`. -/
abbrev fotakisO : fotakis.Profile := ![{0, 1, 2}, {3, 4, 5}, {6}]

/-- Two players, two parallel facilities, `f_0(k) = k`, `f_1(k) = 2`, strategies `{{0}, {1}}`
for both. -/
abbrev twoLink : Game where
  numPlayers := 2
  numFacilities := 2
  strategies := fun _ => {{0}, {1}}
  slope := ![1, 0]
  intercept := ![0, 2]

/-- The profile `({0}, {1})` of `twoLink`. -/
abbrev twoLinkSplit : twoLink.Profile := ![{0}, {1}]

/-- One player, the Wheatstone network: facilities `0 = (s,u)`, `1 = (s,v)`, `2 = (u,v)`,
`3 = (u,t)`, `4 = (v,t)`, strategies its `(s, t)`-paths `{{0, 3}, {1, 4}, {0, 2, 4}}`,
`f_e(k) = k`. -/
abbrev wheatstone : Game where
  numPlayers := 1
  numFacilities := 5
  strategies := fun _ => {{0, 3}, {1, 4}, {0, 2, 4}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- One player, four facilities, strategies `{{0, 2}, {0, 3}, {1, 2}}`, `f_e(k) = k`. -/
abbrev subPaths : Game where
  numPlayers := 1
  numFacilities := 4
  strategies := fun _ => {{0, 2}, {0, 3}, {1, 2}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- One player, four facilities, strategies `{{0, 2}, {0, 3}, {1, 2}, {1, 3}}`, the paths of
`(0 ‖ 1) ∘ (2 ‖ 3)`, `f_e(k) = k`. -/
abbrev squarePaths : Game where
  numPlayers := 1
  numFacilities := 4
  strategies := fun _ => {{0, 2}, {0, 3}, {1, 2}, {1, 3}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- Two players, two facilities, `f_e(k) = k`, strategies `{{0}, {1}}` for player `0` and
`{{0}}` for player `1`. -/
abbrev asymmetric : Game where
  numPlayers := 2
  numFacilities := 2
  strategies := ![{{0}, {1}}, {{0}}]
  slope := fun _ => 1
  intercept := fun _ => 0

/-- One player, two facilities, `f_e(k) = k`, strategies `{{0}, {1}, {0, 1}}`. -/
abbrev chain : Game where
  numPlayers := 1
  numFacilities := 2
  strategies := fun _ => {{0}, {1}, {0, 1}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- `monotone`, lower side: the relation of `lower`, `sumExceeds`, gets weaker as `r` decreases
on valid games. -/
def Stmt_lowerMonotone : Prop :=
  ∀ G : Game, family.valid G → ∀ r r' : ℝ, r' ≤ r → sumExceeds G r → sumExceeds G r'

/-- `monotone`, upper side: the relation of `upper` is the same `sumExceeds`, and it gets weaker
as `r` decreases on valid games. -/
def Stmt_upperMonotone : Prop :=
  ∀ G : Game, family.valid G → ∀ r r' : ℝ, r' ≤ r → sumExceeds G r → sumExceeds G r'

/-- `floor`, upper side: no value below `15/11` is an upper bound. The game `fotakis` of [HM24],
Example 1, is a valid series-parallel network game with a PNE of `Sum = 15` and a profile of
`Sum = 11`, so it exceeds every `c < 15/11`. The value `15/11` itself is not excluded: that game
attains it but does not exceed it, and `sumExceeds` is strict. -/
def Stmt_upperFloor : Prop :=
  ∀ c : Rat, c < 15 / 11 → ¬ upper c

/-- `known`: the game of [HM24], Example 1, in the challenge's terms. It is valid and in the class
`IsSeriesParallelNetworkGame`; the profile `fotakisA` of Fig. 1(b) is a pure Nash equilibrium of
`Sum = 15`; the optimum `fotakisO` of Example 1 is a profile of `Sum = 11`; hence every value
below `15/11` is exceeded. The source's statement that `15/11` is the exact value of the game,
that no profile has `Sum < 11` and no PNE `Sum > 15`, is not part of the target: it needs every
one of the `10^3` profiles. -/
def Stmt_knownFotakis : Prop :=
  family.valid fotakis ∧ IsSeriesParallelNetworkGame fotakis ∧
    fotakis.IsPureNash fotakisA ∧ fotakis.sumCost fotakisA = 15 ∧
    fotakis.IsProfile fotakisO ∧ fotakis.sumCost fotakisO = 11 ∧
    ∀ r : ℝ, r < 15 / 11 → sumExceeds fotakis r

/-- `distinguish`, misreading 1 (the paths of an arbitrary directed acyclic network): the valid,
symmetric game `wheatstone`, whose strategies are the `(s, t)`-paths of the Wheatstone network, is
not in the class `IsSeriesParallelNetworkGame`. -/
def Stmt_notWheatstone : Prop :=
  family.valid wheatstone ∧ wheatstone.IsSymmetric ∧ ¬ IsSeriesParallelNetworkGame wheatstone

/-- `distinguish`, misreading 2 (parallel links only, extension-parallel networks, or linear
latencies only): `fotakis` is valid, in the class, has a strategy of three facilities, and exceeds
`4/3`, the value of the parallel-link and the extension-parallel classes ([HM24], Section 1, after
Fotakis); `twoLink` is valid, in the class, and has the latency `f_1(k) = 2`, with `b_1 = 2 ≠ 0`
and `a_1 = 0`. -/
def Stmt_notTooNarrow : Prop :=
  family.valid fotakis ∧ IsSeriesParallelNetworkGame fotakis ∧
    ({0, 1, 2} : Finset (Fin 7)) ∈ fotakis.strategies 0 ∧ sumExceeds fotakis (4 / 3) ∧
    family.valid twoLink ∧ IsSeriesParallelNetworkGame twoLink ∧
    twoLink.intercept 1 ≠ 0 ∧ twoLink.slope 1 = 0

/-- `distinguish`, misreading 3 (a strategy set that is not exactly the set of all `(s, t)`-paths
of the one network: a subfamily of the paths, a condition on player `0` alone without symmetry, or
another network for each player): `squarePaths`, all four paths of `(0 ‖ 1) ∘ (2 ‖ 3)`, is in the
class; `subPaths`, three of them, is valid and symmetric but not in the class; and `asymmetric`,
whose player `0` has the paths `{{0}, {1}}` of a series-parallel network and whose player `1` has
only `{{0}}`, is valid but neither symmetric nor in the class. -/
def Stmt_allPaths : Prop :=
  family.valid squarePaths ∧ IsSeriesParallelNetworkGame squarePaths ∧
    family.valid subPaths ∧ subPaths.IsSymmetric ∧ ¬ IsSeriesParallelNetworkGame subPaths ∧
    family.valid asymmetric ∧ ¬ asymmetric.IsSymmetric ∧
    ¬ IsSeriesParallelNetworkGame asymmetric

/-- `distinguish`, misreading 4 (series or parallel composition without disjoint edge sets): in
every family of `IsSeriesParallelPaths`, no path is a proper subset of another; the valid,
symmetric game `chain`, with strategies `{{0}, {1}, {0, 1}}`, which the series composition of
`{{0}, {1}}` with itself would give without relabeling, is not in the class. -/
def Stmt_disjointParts : Prop :=
  (∀ (α : Type) [DecidableEq α] (E : Finset α) (paths : Finset (Finset α)),
      IsSeriesParallelPaths E paths → ∀ p ∈ paths, ∀ q ∈ paths, p ⊆ q → p = q) ∧
    family.valid chain ∧ chain.IsSymmetric ∧ ¬ IsSeriesParallelNetworkGame chain

/-- `distinguish`, misreading 5 (the maximum social cost instead of the sum): `twoLink` is valid
and in the class, exceeds `1` for the sum, `Sum(({0},{0})) = 4` against `Sum(({0},{1})) = 3`,
does not exceed `4/3` for the sum, and does not exceed `1` for the maximum, since every profile
has `Max = 2`. -/
def Stmt_sumNotMax : Prop :=
  family.valid twoLink ∧ IsSeriesParallelNetworkGame twoLink ∧
    sumExceeds twoLink 1 ∧ ¬ sumExceeds twoLink (4 / 3) ∧ ¬ maxExceeds twoLink 1

/-- `distinguish`, misreading 6 (the ratio at the best equilibrium, the price of stability, or an
equilibrium with strict inequalities): in `twoLink`, which exceeds `1`, the profile
`twoLinkSplit = ({0}, {1})` is a pure Nash equilibrium of least `Sum` over all profiles, so the
best-equilibrium ratio is `1`; and no profile of `twoLink` is a strict equilibrium, one at which
every switch to another strategy costs the switching player strictly more. In `fotakis` the
optimum `fotakisO` of [HM24], Example 1, is a pure Nash equilibrium too. -/
def Stmt_worstEquilibrium : Prop :=
  sumExceeds twoLink 1 ∧ twoLink.IsPureNash twoLinkSplit ∧
    (∀ Q, twoLink.IsProfile Q → twoLink.sumCost twoLinkSplit ≤ twoLink.sumCost Q) ∧
    (¬ ∃ A, twoLink.IsProfile A ∧
      ∀ i, ∀ S ∈ twoLink.strategies i, S ≠ A i →
        twoLink.cost A i < twoLink.cost (twoLink.deviate A i S) i) ∧
    fotakis.IsPureNash fotakisO

/-- `distinguish`, misreading 7 (the number of players fixed, or the lower bound read as
attained): no valid game of the class with one player exceeds `1`, while the class has valid games
with two players (`twoLink`, exceeding `1`) and three players (`fotakis`, exceeding `4/3`); and
`lower c` says that every value below `c` is exceeded in the class, not that one game exceeds
`c`, with the baseline `27/19`. -/
def Stmt_playersFree : Prop :=
  (∀ G : Game, family.valid G → IsSeriesParallelNetworkGame G → G.numPlayers = 1 →
      ¬ sumExceeds G 1) ∧
    family.valid twoLink ∧ IsSeriesParallelNetworkGame twoLink ∧ twoLink.numPlayers = 2 ∧
    sumExceeds twoLink 1 ∧
    family.valid fotakis ∧ IsSeriesParallelNetworkGame fotakis ∧ fotakis.numPlayers = 3 ∧
    sumExceeds fotakis (4 / 3) ∧
    lowerBaseline = 27 / 19 ∧
    ∀ c : Rat, lower c ↔ (lowerBaseline < c ∧
      ∀ b : ℝ, b < c → LoopGT.Exceeds family IsSeriesParallelNetworkGame sumExceeds b)

/-- `distinguish`, misreading 8 (latencies or graphs too general: other delays than the Setup's,
walks, or edge sets that merely contain a path): on one edge the only family of
`IsSeriesParallelPaths` is `{{0}}`; on two edges it is `{{0}, {1}}` (in parallel) or `{{0, 1}}`
(in series), never a family with both `{0}` and `{0, 1}`; and `upper c` says that no valid game of
the class exceeds `c` in the Setup's `sumExceeds`, whose costs are those of the Setup's latencies
`f_e(k) = a_e k + b_e`, with the baseline `2`. Since `upper c` holds vacuously where no valid
game is in the class, the target also states `Witness` of the class (`twoLink` is one), as
`AGENTS.md`, rule 2, requires beside `LowersUpperBound`. -/
def Stmt_simplePaths : Prop :=
  LoopGT.Witness family IsSeriesParallelNetworkGame ∧
    (∀ paths : Finset (Finset (Fin 1)), IsSeriesParallelPaths Finset.univ paths →
      paths = {{0}}) ∧
    (∀ paths : Finset (Finset (Fin 2)), IsSeriesParallelPaths Finset.univ paths →
      paths = {{0}, {1}} ∨ paths = {{0, 1}}) ∧
    upperBaseline = 2 ∧
    ∀ c : Rat, upper c ↔ ((c : ℝ) < upperBaseline ∧
      ∀ G : Game, family.valid G → IsSeriesParallelNetworkGame G → ¬ sumExceeds G c)

end LoopGT.AffineCongestion.Challenges.AffineSeriesParallelSymmetric.Calibration
