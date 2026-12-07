module

public import LoopGT.Domains.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric

/-!
# Calibration of the challenge `max_cost_series_parallel_symmetric`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/affine_congestion/challenges/max_cost_series_parallel_symmetric/calibration.json` lists
names one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only, from the challenge, the Setup, the Core
and libraries.

The source of the construction behind the cited instances is

  B. Hao and C. Michini, *Inefficiency of pure Nash equilibria in series-parallel network
  congestion games*, preprint, Optimization Online, November 2021,
  https://optimization-online.org/2021/11/8685/ (cited below as [HM21]), Theorem 4 and its proof
  in Section 4.

## The instances

All latencies below are `f_e(k) = a_e k + b_e` with the given `a_e = slope e`,
`b_e = intercept e`; every instance is valid (`Game.Valid`). Players and facilities are indexed
from `0`. `squarePaths` is the set of the four `(s, t)`-paths `{0, 2}, {0, 3}, {1, 2}, {1, 3}` of
the network `(0 ‖ 1) ∘ (2 ‖ 3)`: the edges `0` and `1` from `s` to a middle node `v`, the edges `2`
and `3` from `v` to `t`.

* `twoLink` (I3 of the list of misreadings): two players, two parallel facilities, `f_0(k) = k`,
  `f_1(k) = 2`, strategies `{{0}, {1}}` for both. `twoLinkSame = ({0}, {0})` is a pure Nash
  equilibrium with costs `(2, 2)`, `Sum = 4`, `Max = 2`; `twoLinkSplit = ({0}, {1})` has costs
  `(1, 2)`, `Sum = 3`, the least `Sum`. Every profile has `Max = 2`.
* `twoPairs` (I1): two players, four facilities, strategies `squarePaths` for both, `a = (0, 1, 0,
  1)`, `b = (2, 0, 2, 0)`, so the latencies are `2, k, 2, k`. It is the game that the proof of
  [HM21], Theorem 4, builds from `twoLink` with the equilibrium `twoLinkSame` and the profile
  `twoLinkSplit`: two copies of the two links in series, the copy of `f_0(k) = k` being the
  facilities `1` and `3`, the copy of `f_1(k) = 2` the facilities `0` and `2`; player `i` takes,
  in copy `j`, the link of player `i + j - 1 (mod 2)`. The equilibrium becomes
  `twoPairsA = ({1, 3}, {1, 3})`, with costs `(4, 4)`, and the profile becomes
  `twoPairsO = ({1, 2}, {0, 3})`, with costs `(3, 3)`: `Max` equals the `Sum` of `twoLink` in
  both. `twoPairsB = ({0, 3}, {1, 2})` is a pure Nash equilibrium with `Max = 3`, the least `Max`.
  By exhaustive enumeration the value of `twoPairs` is `4/3`.
* `twoPairsSteep` (I2): `twoPairs` with `a = (1, 2, 1, 2)`, `b = (2, 0, 2, 0)`, so the latencies
  are `k + 2, 2k, k + 2, 2k`. `steepA = ({0, 2}, {1, 3})` is a pure Nash equilibrium with costs
  `(6, 4)`: `Max = 6`, `Sum = 10`. `steepB = ({0, 3}, {1, 2})` has costs `(5, 5)`. The least `Max`
  is `5`; the least `Sum` is `10`, and every pure Nash equilibrium has `Sum = 10`.
* `twoPairsN m`: `2(m + 1)` players on the network of `twoPairs`, `a = (0, 1, 0, 1)` and
  `b = (2(m + 1), 0, 2(m + 1), 0)`; `twoPairsN 0` has the latencies of `twoPairs`. It is the same
  construction with `N = 2(m + 1)` players on two links `f_0(k) = k`, `f_1(k) = N`, whose
  equilibrium puts every player on `f_0` (`Sum = N²`) and whose split profile has
  `Sum = 3N²/4`, with two copies in series instead of `N`, since the split profile has two
  classes of players. `twoPairsNA m`, every player on `{1, 3}`, is a pure Nash equilibrium with
  every cost `4(m + 1)`; `twoPairsNB m`, the first `m + 1` players on `{0, 3}` and the others on
  `{1, 2}`, has every cost `3(m + 1)`. So every game of the family exceeds every `r < 4/3`, with
  arbitrarily many players.
* `subPaths`: two players, four facilities, `f_e(k) = k`, strategies `{{0, 2}, {0, 3}, {1, 2}}`:
  three of the four paths of `squarePaths`.
* `triangle`: two players, three facilities, `f_e(k) = k`, strategies `{{0, 1}, {1, 2}, {0, 2}}`:
  the parallel composition of three two-edge series networks labelled `0-1`, `1-2`, `2-0`, which
  needs a facility on two edges.
* `asymmetric`: two players, two facilities, `f_e(k) = k`, strategies `{{0}}` for player `0` and
  `{{0}, {1}}` for player `1`.

All the values above were checked by exhaustive enumeration of the profiles, `twoPairsN m` for
`m = 0` and `m = 1`.

## Misreadings

Each `distinguish` target rules out the misreading that its `note` names, numbered as in the list
of misreadings given for this challenge. A fact about the class of the challenge is stated through
its own conditions, `IsSeriesParallelNetworkGame` and `seriesParallelWithAtLeast`, or its own
inductive predicate, `IsSeriesParallelPaths`, never by writing the condition again, so that a
change to the challenge's definitions changes the target too.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric.Calibration

open LoopGT.AffineCongestion

/-- The `(s, t)`-paths of the network `(0 ‖ 1) ∘ (2 ‖ 3)`, each as its set of edges. -/
abbrev squarePaths : Finset (Finset (Fin 4)) :=
  {{0, 2}, {0, 3}, {1, 2}, {1, 3}}

/-- I3: two players, two parallel facilities, `f_0(k) = k`, `f_1(k) = 2`, strategies `{{0}, {1}}`
for both. -/
abbrev twoLink : Game where
  numPlayers := 2
  numFacilities := 2
  strategies := fun _ => {{0}, {1}}
  slope := ![1, 0]
  intercept := ![0, 2]

/-- The pure Nash equilibrium `({0}, {0})` of `twoLink`, `Sum = 4`. -/
abbrev twoLinkSame : twoLink.Profile := ![{0}, {0}]

/-- The profile `({0}, {1})` of `twoLink`, `Sum = 3`. -/
abbrev twoLinkSplit : twoLink.Profile := ![{0}, {1}]

/-- I1: two players on the network `(0 ‖ 1) ∘ (2 ‖ 3)`, latencies `2, k, 2, k`. -/
abbrev twoPairs : Game where
  numPlayers := 2
  numFacilities := 4
  strategies := fun _ => squarePaths
  slope := ![0, 1, 0, 1]
  intercept := ![2, 0, 2, 0]

/-- The pure Nash equilibrium `({1, 3}, {1, 3})` of `twoPairs`, costs `(4, 4)`: the image of
`twoLinkSame` in the proof of [HM21], Theorem 4. -/
abbrev twoPairsA : twoPairs.Profile := ![{1, 3}, {1, 3}]

/-- The profile `({1, 2}, {0, 3})` of `twoPairs`, costs `(3, 3)`: the image of `twoLinkSplit` in
the proof of [HM21], Theorem 4. -/
abbrev twoPairsO : twoPairs.Profile := ![{1, 2}, {0, 3}]

/-- The pure Nash equilibrium `({0, 3}, {1, 2})` of `twoPairs`, costs `(3, 3)`, the least `Max`. -/
abbrev twoPairsB : twoPairs.Profile := ![{0, 3}, {1, 2}]

/-- I2: two players on the network `(0 ‖ 1) ∘ (2 ‖ 3)`, latencies `k + 2, 2k, k + 2, 2k`. -/
abbrev twoPairsSteep : Game where
  numPlayers := 2
  numFacilities := 4
  strategies := fun _ => squarePaths
  slope := ![1, 2, 1, 2]
  intercept := ![2, 0, 2, 0]

/-- The pure Nash equilibrium `({0, 2}, {1, 3})` of `twoPairsSteep`, costs `(6, 4)`. -/
abbrev steepA : twoPairsSteep.Profile := ![{0, 2}, {1, 3}]

/-- The profile `({0, 3}, {1, 2})` of `twoPairsSteep`, costs `(5, 5)`. -/
abbrev steepB : twoPairsSteep.Profile := ![{0, 3}, {1, 2}]

/-- `2(m + 1)` players on the network `(0 ‖ 1) ∘ (2 ‖ 3)`, latencies
`2(m + 1), k, 2(m + 1), k`. -/
abbrev twoPairsN (m : ℕ) : Game where
  numPlayers := 2 * (m + 1)
  numFacilities := 4
  strategies := fun _ => squarePaths
  slope := ![0, 1, 0, 1]
  intercept := ![2 * ((m : ℝ) + 1), 0, 2 * ((m : ℝ) + 1), 0]

/-- Every player of `twoPairsN m` on `{1, 3}`: a pure Nash equilibrium, every cost `4(m + 1)`. -/
abbrev twoPairsNA (m : ℕ) : (twoPairsN m).Profile := fun _ => {1, 3}

/-- The first `m + 1` players of `twoPairsN m` on `{0, 3}`, the others on `{1, 2}`: every cost
`3(m + 1)`. -/
abbrev twoPairsNB (m : ℕ) : (twoPairsN m).Profile :=
  fun i => if (i : ℕ) < m + 1 then {0, 3} else {1, 2}

/-- Two players, four facilities, `f_e(k) = k`, strategies `{{0, 2}, {0, 3}, {1, 2}}`. -/
abbrev subPaths : Game where
  numPlayers := 2
  numFacilities := 4
  strategies := fun _ => {{0, 2}, {0, 3}, {1, 2}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- Two players, three facilities, `f_e(k) = k`, strategies `{{0, 1}, {1, 2}, {0, 2}}`. -/
abbrev triangle : Game where
  numPlayers := 2
  numFacilities := 3
  strategies := fun _ => {{0, 1}, {1, 2}, {0, 2}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- Two players, two facilities, `f_e(k) = k`, strategies `{{0}}` for player `0` and
`{{0}, {1}}` for player `1`. -/
abbrev asymmetric : Game where
  numPlayers := 2
  numFacilities := 2
  strategies := ![{{0}}, {{0}, {1}}]
  slope := fun _ => 1
  intercept := fun _ => 0

/-- `monotone`, lower side: the relation of `lower`, `maxExceeds`, gets weaker as `r` decreases
on valid games. -/
def Stmt_lowerMonotone : Prop :=
  ∀ G : Game, family.valid G → ∀ r r' : ℝ, r' ≤ r → maxExceeds G r → maxExceeds G r'

/-- `monotone`, upper side: the relation of `upper` is the same `maxExceeds`, and it gets weaker
as `r` decreases on valid games. -/
def Stmt_upperMonotone : Prop :=
  ∀ G : Game, family.valid G → ∀ r r' : ℝ, r' ≤ r → maxExceeds G r → maxExceeds G r'

/-- `floor`, upper side: no value below `4/3` is an upper bound. For every `M`, the game
`twoPairsN M`, valid, in the class, with `2(M + 1) ≥ M` players, has the pure Nash equilibrium
`twoPairsNA M` of `Max = 4(M + 1)` and the profile `twoPairsNB M` of `Max = 3(M + 1)`, so it
exceeds every `c < 4/3` (the target `playersInLimit`). The value `4/3` itself is not excluded:
these games attain it but do not exceed it, and `maxExceeds` is strict. -/
def Stmt_upperFloor : Prop :=
  ∀ c : Rat, (c : ℝ) < 4 / 3 → ¬ upper c

/-- `known`: the construction of the proof of [HM21], Theorem 4, applied to `twoLink`. `twoLink` is
valid and in the class, `twoLinkSame` is a pure Nash equilibrium of `Sum = 4` and `twoLinkSplit` a
profile of `Sum = 3`. Their images in two copies of the two links in series, `twoPairsA` and
`twoPairsO`, are a pure Nash equilibrium and a profile of `twoPairs`, a valid game of the class,
with `Max(twoPairsA) = Sum(twoLinkSame)` and `Max(twoPairsO) = Sum(twoLinkSplit)`, as the proof
says; hence `twoPairs` exceeds every value below `4/3`. -/
def Stmt_knownSeriesCopies : Prop :=
  family.valid twoLink ∧ IsSeriesParallelNetworkGame twoLink ∧
    twoLink.IsPureNash twoLinkSame ∧ twoLink.sumCost twoLinkSame = 4 ∧
    twoLink.IsProfile twoLinkSplit ∧ twoLink.sumCost twoLinkSplit = 3 ∧
    family.valid twoPairs ∧ IsSeriesParallelNetworkGame twoPairs ∧
    twoPairs.IsPureNash twoPairsA ∧ twoPairs.maxCost twoPairsA = twoLink.sumCost twoLinkSame ∧
    twoPairs.IsProfile twoPairsO ∧ twoPairs.maxCost twoPairsO = twoLink.sumCost twoLinkSplit ∧
    ∀ r : ℝ, r < 4 / 3 → maxExceeds twoPairs r

/-- `distinguish`, misreading 1 (the sum social cost, `sumExceeds`, instead of the maximum,
`maxExceeds`): `twoPairsSteep` is valid, in the class, and exceeds `1` for the maximum
(`Max(steepA) = 6 > 5 = Max(steepB)`) but not for the sum (every pure Nash equilibrium has the
least `Sum`, `10`); `twoLink` is valid, in the class, and exceeds `1` for the sum
(`Sum(twoLinkSame) = 4 > 3`) but not for the maximum (every profile has `Max = 2`). -/
def Stmt_maxNotSum : Prop :=
  family.valid twoPairsSteep ∧ IsSeriesParallelNetworkGame twoPairsSteep ∧
    twoPairsSteep.IsPureNash steepA ∧ twoPairsSteep.maxCost steepA = 6 ∧
    twoPairsSteep.IsProfile steepB ∧ twoPairsSteep.maxCost steepB = 5 ∧
    maxExceeds twoPairsSteep 1 ∧ ¬ sumExceeds twoPairsSteep 1 ∧
    family.valid twoLink ∧ IsSeriesParallelNetworkGame twoLink ∧
    sumExceeds twoLink 1 ∧ ¬ maxExceeds twoLink 1

/-- `distinguish`, misreading 2 (a class too narrow: parallel links, extension-parallel networks,
or networks without the series composition of two networks that both have parallel edges, on
which every pure Nash equilibrium minimises the maximum cost, [HM21], Section 1, after Epstein et
al.): `twoPairs`, the series composition of two pairs of parallel edges, is valid, in the class,
has the strategy `{0, 2}` of two facilities, and exceeds `5/4`; `twoPairsSteep`, on the same
network, is valid, in the class, and exceeds `1`. -/
def Stmt_notTooNarrow : Prop :=
  family.valid twoPairs ∧ IsSeriesParallelNetworkGame twoPairs ∧
    ({0, 2} : Finset (Fin 4)) ∈ twoPairs.strategies 0 ∧ maxExceeds twoPairs (5 / 4) ∧
    family.valid twoPairsSteep ∧ IsSeriesParallelNetworkGame twoPairsSteep ∧
    maxExceeds twoPairsSteep 1

/-- `distinguish`, misreading 3 (any nonempty set of `(s, t)`-paths, or any symmetric strategy set
of paths, instead of the set of all `(s, t)`-paths): `twoPairs`, with all four paths of
`(0 ‖ 1) ∘ (2 ‖ 3)`, is in the class; `subPaths`, with three of them, is valid and symmetric but
not in the class. -/
def Stmt_allPaths : Prop :=
  IsSeriesParallelNetworkGame twoPairs ∧
    family.valid subPaths ∧ subPaths.IsSymmetric ∧ ¬ IsSeriesParallelNetworkGame subPaths

/-- `distinguish`, misreading 4 (facilities attached to the edges by a map that need not be
one-to-one, so that a facility may sit on several edges): `triangle`, the parallel composition of
three two-edge series networks labelled `0-1`, `1-2`, `2-0`, is valid and symmetric but not in the
class, where each facility is one edge. -/
def Stmt_oneFacilityPerEdge : Prop :=
  family.valid triangle ∧ triangle.IsSymmetric ∧ ¬ IsSeriesParallelNetworkGame triangle

/-- `distinguish`, misreading 5 (players with different strategy sets): every game of the class
is symmetric, and `asymmetric`, whose player `0` has `{{0}}` and player `1` has `{{0}, {1}}`, is
valid but not in the class. -/
def Stmt_symmetricStrategies : Prop :=
  (∀ G : Game, IsSeriesParallelNetworkGame G → G.IsSymmetric) ∧
    family.valid asymmetric ∧ ¬ IsSeriesParallelNetworkGame asymmetric

/-- `distinguish`, misreading 6 (the ratio at the best equilibrium, or required of every
equilibrium, instead of at the worst one): `twoPairs` exceeds `1` (through `twoPairsA`), while its
pure Nash equilibrium `twoPairsB` has the least `Max` over all profiles. -/
def Stmt_worstEquilibrium : Prop :=
  maxExceeds twoPairs 1 ∧ twoPairs.IsPureNash twoPairsB ∧
    ∀ Q, twoPairs.IsProfile Q → twoPairs.maxCost twoPairsB ≤ twoPairs.maxCost Q

/-- `distinguish`, misreading 7 (the number of players not fixed: the supremum over all `N`
stated for the limit `N → ∞`), the instances: no valid game of the class with one player exceeds
`1`; `twoPairs` is a valid game of the class with two players that exceeds `1`, and it is not in
`seriesParallelWithAtLeast 3`, the class with at least `3` players; and for every `m`, the game
`twoPairsN m` is valid, has `2(m + 1)` players, is in `seriesParallelWithAtLeast (2 * (m + 1))`,
has the pure Nash equilibrium `twoPairsNA m` of `Max = 4(m + 1)` and the profile `twoPairsNB m`
of `Max = 3(m + 1)`, and exceeds every value below `4/3`. So for every `M` the class with at
least `M` players has a valid game (`Witness`, which `AGENTS.md`, rule 2, requires beside
`LowersUpperBound`). -/
def Stmt_playersInLimit : Prop :=
  (∀ G : Game, family.valid G → IsSeriesParallelNetworkGame G → G.numPlayers = 1 →
      ¬ maxExceeds G 1) ∧
    family.valid twoPairs ∧ IsSeriesParallelNetworkGame twoPairs ∧ twoPairs.numPlayers = 2 ∧
    maxExceeds twoPairs 1 ∧ ¬ seriesParallelWithAtLeast 3 twoPairs ∧
    (∀ m : ℕ, family.valid (twoPairsN m) ∧
      seriesParallelWithAtLeast (2 * (m + 1)) (twoPairsN m) ∧
      (twoPairsN m).IsPureNash (twoPairsNA m) ∧
      (twoPairsN m).maxCost (twoPairsNA m) = 4 * ((m : ℝ) + 1) ∧
      (twoPairsN m).IsProfile (twoPairsNB m) ∧
      (twoPairsN m).maxCost (twoPairsNB m) = 3 * ((m : ℝ) + 1) ∧
      ∀ r : ℝ, r < 4 / 3 → maxExceeds (twoPairsN m) r) ∧
    ∀ M : ℕ, LoopGT.Witness family (seriesParallelWithAtLeast M)

/-- `distinguish`, misreading 7 (the number of players not fixed), the form of the two sides:
`lower c` says that `c > 27/19` and that for every `M` every value below `c` is exceeded by a
valid game of the class with at least `M` players, not by one game with few players; `upper c`
says that `c < 5/2` and that for some `M` no valid game of the class with at least `M` players
exceeds `c`, in the Setup's `maxExceeds`. The guard `Witness` inside `upper` is not written again
on the right: it holds for every `M` (`playersInLimit`), so the equivalence holds with or without
it; a proof from right to left supplies it with `twoPairsN`. -/
def Stmt_limitForm : Prop :=
  lowerBaseline = 27 / 19 ∧ upperBaseline = 5 / 2 ∧
    (∀ c : Rat, lower c ↔ (lowerBaseline < (c : ℝ) ∧
      ∀ M : ℕ, ∀ b : ℝ, b < (c : ℝ) →
        LoopGT.Exceeds family (seriesParallelWithAtLeast M) maxExceeds b)) ∧
    ∀ c : Rat, upper c ↔ ((c : ℝ) < upperBaseline ∧
      ∃ M : ℕ, ∀ G : Game, family.valid G → seriesParallelWithAtLeast M G →
        ¬ maxExceeds G (c : ℝ))

/-- `distinguish`, misreading 8 (networks as simple graphs, without parallel edges): the parallel
composition of two single edges, `{{0}, {1}}` on two edges, is a family of
`IsSeriesParallelPaths`; `twoLink`, on it, and `twoPairs`, the series composition of two such
pairs, are in the class, and so is `twoPairsN m` for every `m`, with `2(m + 1)` players. -/
def Stmt_parallelEdges : Prop :=
  IsSeriesParallelPaths (Finset.univ : Finset (Fin 2)) {{0}, {1}} ∧
    IsSeriesParallelNetworkGame twoLink ∧ IsSeriesParallelNetworkGame twoPairs ∧
    ∀ m : ℕ, IsSeriesParallelNetworkGame (twoPairsN m)

end LoopGT.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric.Calibration
