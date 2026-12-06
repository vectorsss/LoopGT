module

public import LoopGT.Domains.AffineCongestion.Challenges.PavingMatroidSymmetric

/-!
# Calibration of the challenge `paving_matroid_symmetric`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/affine_congestion/challenges/paving_matroid_symmetric/calibration.json` lists names one
`Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only, from the challenge, the Setup, the Core
and libraries.

The source of the cited instance is

  B. Hao and C. Michini, *Price of anarchy in paving matroid congestion games*, ACM Transactions
  on Economics and Computation 14(3) (2026), pp. 1-25, https://doi.org/10.1145/3787968, read in
  the manuscript submitted to the journal,
  https://optimization-online.org/wp-content/uploads/2023/11/TEAC_Matroid.pdf, whose numbering
  this file cites (cited below as [HM26]).

## The instances

All latencies below are `f_e(k) = a_e k + b_e` with the given `a_e = slope e`,
`b_e = intercept e`; every instance is valid (`Game.Valid`). Players and facilities are indexed
from `0`.

* `hmFig1`: the instance of [HM26], Remark 1 and Fig. 1. Two players, six resources
  `r_1, ..., r_6`, here the facilities `0, ..., 5`, with the delays of Fig. 1,
  `d_{r_1}(x) = 4x`, `d_{r_2}(x) = d_{r_3}(x) = 2x`, `d_{r_4}(x) = d_{r_5}(x) = x` and
  `d_{r_6}(x) = 1`. "The paving matroid has rank 3 with `{r_4, r_5, r_6}` being the only circuit
  of size 3", so its bases, every player's strategies, are the twenty `3`-element sets of
  facilities but `{3, 4, 5}`, nineteen sets. In "the PNE state `f`, player 1 uses `r_1`, `r_4` and
  `r_5` and player 2 uses `r_2`, `r_3` and `r_6`": `hmFig1F = ({0, 3, 4}, {1, 2, 5})`, with costs
  `(4 + 1 + 1, 2 + 2 + 1) = (6, 5)` and `Sum = 11`. "In the other state `q`, player 1 uses `r_3`,
  `r_4`, `r_6` and player 2 uses `r_2`, `r_5`, `r_6`": `hmFig1Q = ({2, 3, 5}, {1, 4, 5})`, with
  costs `(4, 4)` and `Sum = 8`. [HM26] uses the instance to show that Lemma 3.4 is tight and does
  not state its price of anarchy; the ratio `11/8` follows from the two states it gives.
  (Enumeration of the `19^2` profiles, not part of any target: the optimum is `8`, the worst pure
  Nash equilibrium costs `11`, so the game's value is exactly `11/8`.)
* `linkGame N`: `N` players, two facilities, `f_0(k) = k`, `f_1(k) = 2`, strategies `{{0}, {1}}`
  for every player, the bases of the uniform matroid `U_{1,2}`, which is paving. For `N = 2`
  (the game `G4/3` of the list of misreadings) its profiles have `Sum` `4` (`({0},{0})`, a weak
  pure Nash equilibrium), `3` (`({0},{1})` and `({1},{0})`, weak pure Nash equilibria) and `4`
  (`({1},{1})`, not an equilibrium), so `sumExceeds (linkGame 2) r ↔ r < 4/3`; every profile has
  `Max = 2`; no profile is a strict equilibrium. For `N = 6` the equilibria are the profiles with
  one or two players on facility `0`, of `Sum` `11` and `12`, and the optimum is `11`.
* `nonUniform`: two players, three facilities, `f_e(k) = k`, strategies `{{0, 2}, {1, 2}}`: the
  bases of the matroid on `{0, 1, 2}` in which `2` is a coloop and `0`, `1` are parallel, of rank
  `2` and with the single circuit `{0, 1}`, of size `2`. It is paving but not uniform.
* `uniform24`: two players, four facilities, `f_e(k) = k`, strategies all six `2`-element sets,
  the bases of `U_{2,4}`.
* `pairGame`: two players, four facilities, `f_e(k) = k`, strategies `{{0, 1}, {2, 3}}`, two of
  the bases of `U_{2,4}` that are not the bases of any matroid.
* `asymmetric`: two players, two facilities, `f_e(k) = k`, strategies `{{0}}` for player `0` and
  `{{1}}` for player `1`. Each is the set of bases of a rank-`1` paving matroid on `Fin 2`.
* `indepGame` and `spanGame`: two players, two facilities, `f_e(k) = k`, strategies the
  independent sets `{∅, {0}, {1}}` and the spanning sets `{{0}, {1}, {0, 1}}` of `U_{1,2}`.
* `zeroGame`: one player, one facility, strategies `{{0}}`, `f_0(k) = 0`: every profile costs `0`.

## Misreadings

Each `distinguish` target rules out the misreading that its `note` names, numbered as in the list
of misreadings given for this challenge (1 to 8); every misreading of the list has a target. A
fact about the class of the challenge is stated through its own condition,
`IsPavingMatroidGame`, or its own `IsPaving`, never by writing the condition again, so that a
change of the challenge's definitions changes the target too. Misreadings 6 and 7 concern the
relation through which `lower` and `upper` state the worst case; `Stmt_strictRatio` and
`Stmt_playersFree` unfold `upper` and `lower` to that relation, `sumExceeds`, so that the facts
about `sumExceeds` and `maxExceeds` in the other targets are facts about the challenge.

The lower bound `13/9` of [HM26], Theorem 1.1, is attained by an instance with six players and
282 bases on thirteen resources ([HM26], Section 4). It is not a target: the targets keep to the
smallest instances, as the calibration's Prover must prove each one, and the floor uses the
two-player instance of Fig. 1 instead.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric.Calibration

open LoopGT.AffineCongestion

/-- The bases of the paving matroid of [HM26], Remark 1 and Fig. 1, with the resources
`r_1, ..., r_6` numbered `0, ..., 5`: every `3`-element set of facilities but the circuit
`{r_4, r_5, r_6} = {3, 4, 5}`. -/
abbrev hmFig1Bases : Finset (Finset (Fin 6)) :=
  (Finset.univ.powersetCard 3).erase {3, 4, 5}

/-- The instance of [HM26], Remark 1 and Fig. 1: two players, the bases `hmFig1Bases` as every
player's strategies, and the delays `d_{r_1}(x) = 4x`, `d_{r_2}(x) = d_{r_3}(x) = 2x`,
`d_{r_4}(x) = d_{r_5}(x) = x`, `d_{r_6}(x) = 1`. -/
abbrev hmFig1 : Game where
  numPlayers := 2
  numFacilities := 6
  strategies := fun _ => hmFig1Bases
  slope := ![4, 2, 2, 1, 1, 0]
  intercept := ![0, 0, 0, 0, 0, 1]

/-- The PNE `f` of [HM26], Remark 1 and Fig. 1: player 1 uses `r_1, r_4, r_5`, player 2 uses
`r_2, r_3, r_6`. -/
abbrev hmFig1F : hmFig1.Profile := ![{0, 3, 4}, {1, 2, 5}]

/-- The state `q` of [HM26], Remark 1 and Fig. 1: player 1 uses `r_3, r_4, r_6`, player 2 uses
`r_2, r_5, r_6`. -/
abbrev hmFig1Q : hmFig1.Profile := ![{2, 3, 5}, {1, 4, 5}]

/-- `N` players, two facilities, `f_0(k) = k`, `f_1(k) = 2`, strategies `{{0}, {1}}` for every
player: the bases of `U_{1,2}`. -/
abbrev linkGame (N : ℕ) : Game where
  numPlayers := N
  numFacilities := 2
  strategies := fun _ => {{0}, {1}}
  slope := ![1, 0]
  intercept := ![0, 2]

/-- The profile `({0}, {1})` of `linkGame 2`. -/
abbrev linkSplit : (linkGame 2).Profile := ![{0}, {1}]

/-- Two players, three facilities, `f_e(k) = k`, strategies `{{0, 2}, {1, 2}}` for both. -/
abbrev nonUniform : Game where
  numPlayers := 2
  numFacilities := 3
  strategies := fun _ => {{0, 2}, {1, 2}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- Two players, four facilities, `f_e(k) = k`, strategies all six `2`-element sets of
facilities, the bases of `U_{2,4}`. -/
abbrev uniform24 : Game where
  numPlayers := 2
  numFacilities := 4
  strategies := fun _ => Finset.univ.powersetCard 2
  slope := fun _ => 1
  intercept := fun _ => 0

/-- Two players, four facilities, `f_e(k) = k`, strategies `{{0, 1}, {2, 3}}` for both. -/
abbrev pairGame : Game where
  numPlayers := 2
  numFacilities := 4
  strategies := fun _ => {{0, 1}, {2, 3}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- Two players, two facilities, `f_e(k) = k`; player `0` has the one strategy `{0}`, player `1`
the one strategy `{1}`. -/
abbrev asymmetric : Game where
  numPlayers := 2
  numFacilities := 2
  strategies := ![{{0}}, {{1}}]
  slope := fun _ => 1
  intercept := fun _ => 0

/-- Two players, two facilities, `f_e(k) = k`, strategies `{∅, {0}, {1}}` for both: the
independent sets of `U_{1,2}`. -/
abbrev indepGame : Game where
  numPlayers := 2
  numFacilities := 2
  strategies := fun _ => {∅, {0}, {1}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- Two players, two facilities, `f_e(k) = k`, strategies `{{0}, {1}, {0, 1}}` for both: the
spanning sets of `U_{1,2}`. -/
abbrev spanGame : Game where
  numPlayers := 2
  numFacilities := 2
  strategies := fun _ => {{0}, {1}, {0, 1}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- One player, one facility, strategies `{{0}}`, `f_0(k) = 0`. -/
abbrev zeroGame : Game where
  numPlayers := 1
  numFacilities := 1
  strategies := fun _ => {{0}}
  slope := fun _ => 0
  intercept := fun _ => 0

/-- `monotone`, lower side: the relation of `lower`, `sumExceeds`, gets weaker as `r` decreases
on valid games. -/
def Stmt_lowerMonotone : Prop :=
  ∀ G : Game, family.valid G → ∀ r r' : ℝ, r' ≤ r → sumExceeds G r → sumExceeds G r'

/-- `monotone`, upper side: the relation of `upper` is the same `sumExceeds`, and it gets weaker
as `r` decreases on valid games. -/
def Stmt_upperMonotone : Prop :=
  ∀ G : Game, family.valid G → ∀ r r' : ℝ, r' ≤ r → sumExceeds G r → sumExceeds G r'

/-- `floor`, upper side: no value below `11/8` is an upper bound. The instance `hmFig1` of
[HM26], Remark 1 and Fig. 1, is a valid symmetric paving matroid game with the PNE `f` of
`Sum = 11` and the state `q` of `Sum = 8`, so it exceeds every `c < 11/8`. The value `11/8` itself
is not excluded: that game attains it but does not exceed it, and `sumExceeds` is strict. -/
def Stmt_upperFloor : Prop :=
  ∀ c : Rat, (c : ℝ) < 11 / 8 → ¬ upper c

/-- `known`: the instance of [HM26], Remark 1 and Fig. 1, in the challenge's terms. It is valid
and in the class `IsPavingMatroidGame`; the state `f` is a pure Nash equilibrium of `Sum = 11`
(player 1 cannot replace `r_1` by `r_6`, since `{r_4, r_5, r_6}` is a circuit); the state `q` is
a profile of `Sum = 8`; hence every value below `11/8` is exceeded. -/
def Stmt_knownHMFig1 : Prop :=
  family.valid hmFig1 ∧ IsPavingMatroidGame hmFig1 ∧
    hmFig1.IsPureNash hmFig1F ∧ hmFig1.sumCost hmFig1F = 11 ∧
    hmFig1.IsProfile hmFig1Q ∧ hmFig1.sumCost hmFig1Q = 8 ∧
    ∀ r : ℝ, r < 11 / 8 → sumExceeds hmFig1 r

/-- `distinguish`, misreading 1 (circuits strictly larger than the rank, or every set of rank many
facilities a basis, so that only uniform matroids remain): the valid game `nonUniform` is in the
class, although its strategies are not all the `2`-element sets (`{0, 1}` is not one); and in
every matroid on `Fin 3` whose bases are its strategies, `{0, 1}` is a circuit with exactly as
many elements as the rank, `2`. -/
def Stmt_notOnlyUniform : Prop :=
  family.valid nonUniform ∧ IsPavingMatroidGame nonUniform ∧
    ({0, 1} : Finset (Fin 3)) ∉ nonUniform.strategies 0 ∧
    ∀ M : Matroid (Fin 3),
      (∀ T : Finset (Fin 3), T ∈ nonUniform.strategies 0 ↔ M.IsBase (T : Set (Fin 3))) →
        M.IsCircuit ({0, 1} : Set (Fin 3)) ∧ M.eRank = 2 ∧
          ({0, 1} : Set (Fin 3)).encard = 2

/-- `distinguish`, misreading 2 (strategies only a subfamily of the bases, or equal-size sets
without the basis exchange property): the valid symmetric game `pairGame`, whose two strategies are
bases of `U_{2,4}`, is not in the class, while `uniform24`, with all the bases of `U_{2,4}`, is. -/
def Stmt_exactlyBases : Prop :=
  family.valid pairGame ∧ pairGame.IsSymmetric ∧
    (∀ T ∈ pairGame.strategies 0, T ∈ uniform24.strategies 0) ∧
    ¬ IsPavingMatroidGame pairGame ∧
    family.valid uniform24 ∧ IsPavingMatroidGame uniform24

/-- `distinguish`, misreading 3 (symmetry dropped, a paving matroid of its own for each player):
each player of the valid game `asymmetric` has as strategies exactly the bases of a paving
matroid of its own, but the game is not symmetric and not in the class. -/
def Stmt_symmetric : Prop :=
  family.valid asymmetric ∧
    (∀ i, ∃ M : Matroid (Fin 2), IsPaving M ∧
      ∀ T : Finset (Fin 2), T ∈ asymmetric.strategies i ↔ M.IsBase (T : Set (Fin 2))) ∧
    ¬ asymmetric.IsSymmetric ∧ ¬ IsPavingMatroidGame asymmetric

/-- `distinguish`, misreading 4 (the independent sets or the spanning sets of the matroid as
strategies instead of its bases): the valid symmetric games `indepGame`, on the independent sets
of `U_{1,2}`, and `spanGame`, on its spanning sets, are not in the class, while `linkGame 2`, on
its bases, is. -/
def Stmt_basesNotIndep : Prop :=
  family.valid indepGame ∧ indepGame.IsSymmetric ∧ ¬ IsPavingMatroidGame indepGame ∧
    family.valid spanGame ∧ spanGame.IsSymmetric ∧ ¬ IsPavingMatroidGame spanGame ∧
    family.valid (linkGame 2) ∧ IsPavingMatroidGame (linkGame 2)

/-- `distinguish`, misreading 5 (the best equilibrium, every equilibrium, or strict equilibria
instead of some weak pure Nash equilibrium): `linkGame 2` is in the class and exceeds `1`; the
profile `linkSplit = ({0}, {1})` is a pure Nash equilibrium of least `Sum` over all profiles, so
the ratio at the best equilibrium is `1`; and no profile of `linkGame 2` is a strict
equilibrium, one at which every switch to another strategy costs the switching player strictly
more. -/
def Stmt_worstEquilibrium : Prop :=
  IsPavingMatroidGame (linkGame 2) ∧ sumExceeds (linkGame 2) 1 ∧
    (linkGame 2).IsPureNash linkSplit ∧
    (∀ Q, (linkGame 2).IsProfile Q → (linkGame 2).sumCost linkSplit ≤ (linkGame 2).sumCost Q) ∧
    ¬ ∃ A, (linkGame 2).IsProfile A ∧
      ∀ i, ∀ S ∈ (linkGame 2).strategies i, S ≠ A i →
        (linkGame 2).cost A i < (linkGame 2).cost ((linkGame 2).deviate A i S) i

/-- `distinguish`, misreading 6 (the maximum social cost instead of the sum): `linkGame 2` is
valid and in the class, exceeds `1` for the sum, `Sum(({0},{0})) = 4` against
`Sum(({0},{1})) = 3`, and does not exceed `1` for the maximum, since every profile has
`Max = 2`. -/
def Stmt_sumNotMax : Prop :=
  family.valid (linkGame 2) ∧ IsPavingMatroidGame (linkGame 2) ∧
    sumExceeds (linkGame 2) 1 ∧ ¬ maxExceeds (linkGame 2) 1

/-- `distinguish`, misreading 7 (a weak or reversed comparison, or a ratio with division and
`sSup`): `linkGame 2` exceeds exactly the values below its ratio `4/3`, so not `4/3` itself; the
valid game `zeroGame` of the class, whose optimum costs `0`, exceeds no value; and `upper c` says
that no valid game of the class exceeds `c` in `sumExceeds`, with the baseline `17/7`. Since
`upper c` holds vacuously where no valid game is in the class, the target also states `Witness`
of the class, as `AGENTS.md`, rule 2, requires beside `LowersUpperBound`. -/
def Stmt_strictRatio : Prop :=
  (∀ r : ℝ, sumExceeds (linkGame 2) r ↔ r < 4 / 3) ∧
    family.valid zeroGame ∧ IsPavingMatroidGame zeroGame ∧ (∀ r : ℝ, ¬ sumExceeds zeroGame r) ∧
    LoopGT.Witness family IsPavingMatroidGame ∧
    upperBaseline = 17 / 7 ∧
    ∀ c : Rat, upper c ↔ ((c : ℝ) < upperBaseline ∧
      ∀ G : Game, family.valid G → IsPavingMatroidGame G → ¬ sumExceeds G c)

/-- `distinguish`, misreading 8 (the number of players fixed or bounded): for every `N ≥ 1` the
valid game `linkGame N` with `N` players is in the class; `linkGame 2` and `linkGame 6` exceed
`1`; and `lower c` says that every value below `c` is exceeded by some valid game of the class,
whatever its number of players, with the baseline `13/9`. -/
def Stmt_playersFree : Prop :=
  (∀ N : ℕ, 1 ≤ N → family.valid (linkGame N) ∧ IsPavingMatroidGame (linkGame N)) ∧
    (linkGame 2).numPlayers = 2 ∧ sumExceeds (linkGame 2) 1 ∧
    (linkGame 6).numPlayers = 6 ∧ sumExceeds (linkGame 6) 1 ∧
    lowerBaseline = 13 / 9 ∧
    ∀ c : Rat, lower c ↔ (lowerBaseline < (c : ℝ) ∧
      ∀ b : ℝ, b < (c : ℝ) → LoopGT.Exceeds family IsPavingMatroidGame sumExceeds b)

end LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric.Calibration
