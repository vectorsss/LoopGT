module

public import LoopGT.Domains.AffineCongestion.Challenges.KUniformSymmetric

/-!
# Calibration of the challenge `k_uniform_symmetric`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/affine_congestion/challenges/k_uniform_symmetric/calibration.json` lists names one
`Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only, from the challenge, the Setup, the Core
and libraries.

The source of the cited instance is

  J. de Jong, M. Klimm and M. Uetz, *Efficiency of equilibria in uniform matroid congestion
  games*, SAGT 2016, LNCS 9928, pp. 105-116, https://doi.org/10.1007/978-3-662-53354-3_9, read in
  the published chapter,
  https://ris.utwente.nl/ws/files/5288654/chp_3A10.1007_2F978-3-662-53354-3_9.pdf
  (cited below as [JKU16]).

The baselines are those of the challenge, from [JKSU17] (J. de Jong, W. Kern, B. Steenhuisen and
M. Uetz, WAOA 2017, https://doi.org/10.1007/978-3-319-89441-6_23).

## The instances

All latencies below are `f_e(x) = a_e x + b_e` with the given `a_e = slope e`,
`b_e = intercept e`; every instance is valid (`Game.Valid`). Players and facilities are indexed
from `0`. Every strategy set of an instance of the class is written
`Finset.univ.powersetCard k`, the form of `IsKUniformGame`.

* `jkuEx1`: the instance of [JKU16], Example 1 and Fig. 1, a symmetric `4`-uniform game: three
  players, seven resources `1, ..., 7`, here the facilities `0, ..., 6`, with
  `c_1(x) = c_2(x) = 1` and `c_r(x) = x` for `r ∈ {3, ..., 7}`, and strategies "to choose exactly
  4 resources". Read from Fig. 1: in the Nash equilibrium (lower profile) players 1 and 2 use
  resources `1, 2, 4, 5` and player 3 uses `1, 3, 6, 7`, so
  `jkuEx1NE = ({0, 1, 3, 4}, {0, 1, 3, 4}, {0, 2, 5, 6})`, with costs `(6, 6, 4)` and `Sum = 16`;
  in the system optimum (upper profile) player 1 uses `1, 2, 3, 4`, player 2 uses `1, 2, 3, 5`
  and player 3 uses `1, 2, 6, 7`, so `jkuEx1Opt = ({0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 5, 6})`, with
  costs `(5, 5, 4)` and `Sum = 14`. [JKU16]: "This Nash equilibrium has a total cost of 16. The
  price of anarchy of this instance is 16/14 ≈ 1.14." (Enumeration of the `35^3` profiles, not
  part of any target: the optimum is `14` and the worst pure Nash equilibrium costs `16`.)
* `linkGame N`: `N` players, two facilities, `f_0(x) = x`, `f_1(x) = 2`, strategies all
  `1`-element sets, `{{0}, {1}}`, for every player (`k = 1`). For `N = 2` (the game G1 of the list
  of misreadings) its profiles have `Sum` `4` (`({0},{0})`, a weak pure Nash equilibrium), `3`
  (`({0},{1})` and `({1},{0})`, weak pure Nash equilibria) and `4` (`({1},{1})`, not an
  equilibrium), so `sumExceeds (linkGame 2) r ↔ r < 4/3`; every profile has `Max = 2`; no profile
  is a strict equilibrium.
* `g2`: the game G2 of the list of misreadings, `k = 2`: two players, three facilities,
  `f_0(x) = x`, `f_1(x) = 2`, `f_2(x) = 0`, strategies all `2`-element sets. `({0,2}, {0,2})` is a
  pure Nash equilibrium of `Sum = 4` and `({0,2}, {1,2})` has `Sum = 3`.
* `soloGame k`: one player, `k` facilities, `f_e(x) = x`, strategies all `k`-element sets, that
  is the one set of all facilities. It is a valid game of the class for every `k`, `0` included.
* `zeroGame`: one player, one facility, `f_0(x) = 0`, strategies `{{0}}` (`k = 1`): every profile
  costs `0`. `kZeroGame`: one player, one facility, `f_0(x) = x`, strategies all `0`-element
  sets, `{∅}`: every profile costs `0`.
* `partialGame`: one player, two facilities, `f_e(x) = 0`, strategies `{{0}}`: a symmetric game
  whose strategies all have one element but are not all the `1`-element sets.
* `atMostOne` and `atLeastOne`: two players, two facilities, `f_e(x) = x`, strategies
  `{∅, {0}, {1}}` and `{{0}, {1}, {0, 1}}` for both.
* `mixedK`: two players, two facilities, `f_e(x) = x`; player `0` has all `1`-element sets,
  `{{0}, {1}}`, player `1` all `2`-element sets, `{{0, 1}}`.

## Misreadings

Each `distinguish` target rules out the misreading that its `note` names, numbered as in the list
of misreadings given for this challenge (1 to 8); every misreading of the list has a target, and
misreading 8 has two, one for the ratio and one for the supremum that defines `lowerBaseline`. A
fact about the class of the challenge is stated through its own condition, `IsKUniformGame`,
never by writing the condition again, so that a change of the challenge's definitions changes the
target too. `Stmt_playersFree` and `Stmt_strictRatio` unfold `upper` and `lower` to the relation
through which they state the worst case, `sumExceeds`, so that the facts about `sumExceeds` and
`maxExceeds` in the other targets are facts about the challenge.

The lower bound `lowerBaseline ≈ 1.35188` of [JKSU17], Section 6, is approached only by instances
whose number of players and `k` grow together; one of them, `α = 7/3`, `β = 5/2`, `|U| = 15`, has
27 players, 455 resources and `k = 35`. It is not a target: the targets keep to the smallest
instances, as the calibration's Prover must prove each one. `Stmt_lowerBaselineSup` checks the
value of [JKSU17], equation (12), at those parameters, `415/307`, instead, and the floor uses the
three-player instance of [JKU16], Example 1.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.KUniformSymmetric.Calibration

open LoopGT.AffineCongestion

/-- The instance of [JKU16], Example 1 and Fig. 1: three players, seven facilities, strategies all
`4`-element sets, `c_1(x) = c_2(x) = 1` (facilities `0`, `1`) and `c_r(x) = x` for
`r = 3, ..., 7` (facilities `2, ..., 6`). -/
abbrev jkuEx1 : Game where
  numPlayers := 3
  numFacilities := 7
  strategies := fun _ => Finset.univ.powersetCard 4
  slope := ![0, 0, 1, 1, 1, 1, 1]
  intercept := ![1, 1, 0, 0, 0, 0, 0]

/-- The Nash equilibrium of [JKU16], Example 1 (lower profile of Fig. 1): players 1 and 2 use
resources `1, 2, 4, 5`, player 3 uses resources `1, 3, 6, 7`. -/
abbrev jkuEx1NE : jkuEx1.Profile := ![{0, 1, 3, 4}, {0, 1, 3, 4}, {0, 2, 5, 6}]

/-- The system optimum of [JKU16], Example 1 (upper profile of Fig. 1): player 1 uses resources
`1, 2, 3, 4`, player 2 uses `1, 2, 3, 5`, player 3 uses `1, 2, 6, 7`. -/
abbrev jkuEx1Opt : jkuEx1.Profile := ![{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 5, 6}]

/-- `N` players, two facilities, `f_0(x) = x`, `f_1(x) = 2`, strategies all `1`-element sets of
facilities for every player. -/
abbrev linkGame (N : ℕ) : Game where
  numPlayers := N
  numFacilities := 2
  strategies := fun _ => Finset.univ.powersetCard 1
  slope := ![1, 0]
  intercept := ![0, 2]

/-- The profile `({0}, {0})` of `linkGame 2`. -/
abbrev linkBoth : (linkGame 2).Profile := ![{0}, {0}]

/-- The profile `({0}, {1})` of `linkGame 2`. -/
abbrev linkSplit : (linkGame 2).Profile := ![{0}, {1}]

/-- Two players, three facilities, `f_0(x) = x`, `f_1(x) = 2`, `f_2(x) = 0`, strategies all
`2`-element sets of facilities for both. -/
abbrev g2 : Game where
  numPlayers := 2
  numFacilities := 3
  strategies := fun _ => Finset.univ.powersetCard 2
  slope := ![1, 0, 0]
  intercept := ![0, 2, 0]

/-- One player, `k` facilities, `f_e(x) = x`, strategies all `k`-element sets of facilities. -/
abbrev soloGame (k : ℕ) : Game where
  numPlayers := 1
  numFacilities := k
  strategies := fun _ => Finset.univ.powersetCard k
  slope := fun _ => 1
  intercept := fun _ => 0

/-- One player, one facility, strategies `{{0}}`, `f_0(x) = 0`. -/
abbrev zeroGame : Game where
  numPlayers := 1
  numFacilities := 1
  strategies := fun _ => Finset.univ.powersetCard 1
  slope := fun _ => 0
  intercept := fun _ => 0

/-- One player, one facility, `f_0(x) = x`, strategies all `0`-element sets, `{∅}`. -/
abbrev kZeroGame : Game where
  numPlayers := 1
  numFacilities := 1
  strategies := fun _ => Finset.univ.powersetCard 0
  slope := fun _ => 1
  intercept := fun _ => 0

/-- One player, two facilities, `f_e(x) = 0`, strategies `{{0}}`. -/
abbrev partialGame : Game where
  numPlayers := 1
  numFacilities := 2
  strategies := fun _ => {{0}}
  slope := fun _ => 0
  intercept := fun _ => 0

/-- Two players, two facilities, `f_e(x) = x`, strategies the sets of at most one facility,
`{∅, {0}, {1}}`, for both. -/
abbrev atMostOne : Game where
  numPlayers := 2
  numFacilities := 2
  strategies := fun _ => {∅, {0}, {1}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- Two players, two facilities, `f_e(x) = x`, strategies the sets of at least one facility,
`{{0}, {1}, {0, 1}}`, for both. -/
abbrev atLeastOne : Game where
  numPlayers := 2
  numFacilities := 2
  strategies := fun _ => {{0}, {1}, {0, 1}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- Two players, two facilities, `f_e(x) = x`; player `0` has the strategies `{{0}, {1}}`, player
`1` the one strategy `{0, 1}`. -/
abbrev mixedK : Game where
  numPlayers := 2
  numFacilities := 2
  strategies := ![{{0}, {1}}, {{0, 1}}]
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

/-- `floor`, upper side: no value below `8/7 = 16/14` is an upper bound. The instance `jkuEx1` of
[JKU16], Example 1 and Fig. 1, is a valid symmetric `4`-uniform game with a pure Nash equilibrium
of `Sum = 16` and a profile of `Sum = 14`, so it exceeds every `c < 8/7`. The value `8/7` itself
is not excluded by this instance: it attains `8/7` but does not exceed it, and `sumExceeds` is
strict. -/
def Stmt_upperFloor : Prop :=
  ∀ c : Rat, (c : ℝ) < 8 / 7 → ¬ upper c

/-- `known`: the instance of [JKU16], Example 1 and Fig. 1, in the challenge's terms. It is valid
and in the class `IsKUniformGame`; the profile of the lower half of Fig. 1 is a pure Nash
equilibrium of `Sum = 16`; the profile of the upper half is a profile of `Sum = 14`; hence every
value below `16/14 = 8/7` is exceeded. -/
def Stmt_knownJKUEx1 : Prop :=
  family.valid jkuEx1 ∧ IsKUniformGame jkuEx1 ∧
    jkuEx1.IsPureNash jkuEx1NE ∧ jkuEx1.sumCost jkuEx1NE = 16 ∧
    jkuEx1.IsProfile jkuEx1Opt ∧ jkuEx1.sumCost jkuEx1Opt = 14 ∧
    ∀ r : ℝ, r < 8 / 7 → sumExceeds jkuEx1 r

/-- `distinguish`, misreading 1 (some sets of exactly `k` facilities, or sets of at most or at
least `k` facilities, instead of all the sets of exactly `k` facilities): the valid symmetric game
`partialGame`, whose strategies all have one element, is not in the class, since `{1}` is
missing; the valid symmetric games `atMostOne`, which allows `∅`, and `atLeastOne`, which allows
`{0, 1}`, are not in the class; and the strategies of `linkGame 2`, which is, are exactly
`{{0}, {1}}`. -/
def Stmt_allKSets : Prop :=
  family.valid partialGame ∧ partialGame.IsSymmetric ∧
    (∀ S ∈ partialGame.strategies 0, S.card = 1) ∧ ¬ IsKUniformGame partialGame ∧
    family.valid atMostOne ∧ atMostOne.IsSymmetric ∧ ¬ IsKUniformGame atMostOne ∧
    family.valid atLeastOne ∧ atLeastOne.IsSymmetric ∧ ¬ IsKUniformGame atLeastOne ∧
    family.valid (linkGame 2) ∧ IsKUniformGame (linkGame 2) ∧
    (linkGame 2).strategies 0 = {{0}, {1}}

/-- `distinguish`, misreading 2 (`k` chosen per player, so that the game need not be symmetric):
each player of the valid game `mixedK` has as strategies all the sets of exactly `k` facilities
for a `k` of its own, `1` and `2`, but the game is not symmetric and not in the class. -/
def Stmt_oneK : Prop :=
  family.valid mixedK ∧
    (∀ i, ∃ k : ℕ, mixedK.strategies i = Finset.univ.powersetCard k) ∧
    ¬ mixedK.IsSymmetric ∧ ¬ IsKUniformGame mixedK

/-- `distinguish`, misreading 3 (the worst case only over many players, or the asymptotic bound
`1.35189` of [JKSU17], Theorem 1, as an upper baseline over all `N`): for every `N ≥ 1` the valid
game `linkGame N` with `N` players is in the class; `linkGame 2`, with two players, exceeds `1`;
the upper baseline is `1.4131`, the bound of [JKSU17] for all instances; `upper c` says that no
valid game of the class exceeds `c`, whatever its number of players, and `lower c` that every
value below `c` is exceeded by some valid game of the class, whatever its number of players.
Since `upper c` holds vacuously where no valid game is in the class, the target also states
`Witness` of the class, as `AGENTS.md`, rule 2, requires beside `LowersUpperBound`. -/
def Stmt_playersFree : Prop :=
  (∀ N : ℕ, 1 ≤ N → family.valid (linkGame N) ∧ IsKUniformGame (linkGame N)) ∧
    (linkGame 2).numPlayers = 2 ∧ sumExceeds (linkGame 2) 1 ∧
    LoopGT.Witness family IsKUniformGame ∧
    upperBaseline = 14131 / 10000 ∧
    (∀ c : Rat, upper c ↔ ((c : ℝ) < upperBaseline ∧
      ∀ G : Game, family.valid G → IsKUniformGame G → ¬ sumExceeds G c)) ∧
    ∀ c : Rat, lower c ↔ (lowerBaseline < (c : ℝ) ∧
      ∀ b : ℝ, b < (c : ℝ) → LoopGT.Exceeds family IsKUniformGame sumExceeds b)

/-- `distinguish`, misreading 4 (`k` fixed, such as `k = 1`, instead of the supremum over all
`k`): for every `k`, `0` included, the valid game `soloGame k` is in the class with strategies of
`k` elements; `linkGame 2` (`k = 1`) and `g2` (`k = 2`) are both valid, in the class and exceed
`1`; and `4/3`, the value for `k = 1`, does not win the lower side, since `lowerBaseline` is
above it. -/
def Stmt_kFree : Prop :=
  (∀ k : ℕ, family.valid (soloGame k) ∧ IsKUniformGame (soloGame k) ∧
      ∀ S ∈ (soloGame k).strategies 0, S.card = k) ∧
    family.valid (linkGame 2) ∧ IsKUniformGame (linkGame 2) ∧ sumExceeds (linkGame 2) 1 ∧
    family.valid g2 ∧ IsKUniformGame g2 ∧ sumExceeds g2 1 ∧
    ¬ lower (4 / 3)

/-- `distinguish`, misreading 5 (linear latencies only, positive slopes only, or the same latency
on every facility): `linkGame 2` is valid, in the class and exceeds `1`, although facility `1`
has slope `0` and intercept `2`, and the two facilities have different latencies. -/
def Stmt_affineLatencies : Prop :=
  family.valid (linkGame 2) ∧ IsKUniformGame (linkGame 2) ∧ sumExceeds (linkGame 2) 1 ∧
    (linkGame 2).slope 1 = 0 ∧ (linkGame 2).intercept 1 = 2 ∧
    (linkGame 2).slope 0 ≠ (linkGame 2).slope 1

/-- `distinguish`, misreading 6 (the maximum social cost instead of the sum): `linkGame 2` is
valid and in the class, exceeds `1` for the sum, `Sum(({0},{0})) = 4` against
`Sum(({0},{1})) = 3`, and does not exceed `1` for the maximum, since every profile has
`Max = 2`. -/
def Stmt_sumNotMax : Prop :=
  family.valid (linkGame 2) ∧ IsKUniformGame (linkGame 2) ∧
    sumExceeds (linkGame 2) 1 ∧ ¬ maxExceeds (linkGame 2) 1

/-- `distinguish`, misreading 7 (the best equilibrium, every equilibrium, or strict equilibria
instead of some weak pure Nash equilibrium): `linkGame 2` is in the class and exceeds `1` through
the weak pure Nash equilibrium `linkBoth = ({0}, {0})` of `Sum = 4`; the profile
`linkSplit = ({0}, {1})` is a pure Nash equilibrium of least `Sum` over all profiles, so the
ratio at the best equilibrium is `1`; and no profile of `linkGame 2` is a strict equilibrium, one
at which every switch to another strategy costs the switching player strictly more. -/
def Stmt_worstEquilibrium : Prop :=
  IsKUniformGame (linkGame 2) ∧ sumExceeds (linkGame 2) 1 ∧
    (linkGame 2).IsPureNash linkBoth ∧ (linkGame 2).sumCost linkBoth = 4 ∧
    (linkGame 2).IsPureNash linkSplit ∧
    (∀ Q, (linkGame 2).IsProfile Q → (linkGame 2).sumCost linkSplit ≤ (linkGame 2).sumCost Q) ∧
    ¬ ∃ A, (linkGame 2).IsProfile A ∧
      ∀ i, ∀ S ∈ (linkGame 2).strategies i, S ≠ A i →
        (linkGame 2).cost A i < (linkGame 2).cost ((linkGame 2).deviate A i S) i

/-- `distinguish`, misreading 8, the ratio (a weak comparison, or a ratio with division and
`sSup`, so that a game whose costs are all `0` exceeds every bound): `linkGame 2` exceeds exactly
the values below its ratio `4/3`, so not `4/3` itself; the valid games `zeroGame` and
`kZeroGame` of the class, all of whose profiles cost `0`, exceed no value, `2` included. -/
def Stmt_strictRatio : Prop :=
  (∀ r : ℝ, sumExceeds (linkGame 2) r ↔ r < 4 / 3) ∧
    family.valid zeroGame ∧ IsKUniformGame zeroGame ∧ (∀ r : ℝ, ¬ sumExceeds zeroGame r) ∧
    family.valid kZeroGame ∧ IsKUniformGame kZeroGame ∧ (∀ r : ℝ, ¬ sumExceeds kZeroGame r)

/-- `distinguish`, misreading 8, the supremum (`lowerBaseline`, a `⨆` in `ℝ`, read as `0`, the
value Mathlib gives the supremum of a set that is not bounded above): the value of [JKSU17],
equation (12), at `α = 7/3`, `β = 5/2` is `415/307 ≈ 1.35179`; `lowerBaseline` is at least that
value, so it is the true supremum and not `0`; and it lies below the upper baseline `1.4131`, so
the two published bounds are consistent and the gap between them is not empty. -/
def Stmt_lowerBaselineSup : Prop :=
  lowerValue (7 / 3) (5 / 2) = 415 / 307 ∧ (415 / 307 : ℝ) ≤ lowerBaseline ∧
    lowerBaseline < upperBaseline

end LoopGT.AffineCongestion.Challenges.KUniformSymmetric.Calibration
