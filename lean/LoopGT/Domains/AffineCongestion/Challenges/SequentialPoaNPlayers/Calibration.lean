module

public import LoopGT.Domains.AffineCongestion.Challenges.SequentialPoaNPlayers

/-!
# Calibration of the challenge `sequential_poa_n_players`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/affine_congestion/challenges/sequential_poa_n_players/calibration.json` lists names one
`Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only, from the challenge, the Setup, the Core
and libraries.

Sources, cited as in the challenge's file: [CJKU19] is J. Correa, J. de Jong, B. de Keijzer and
M. Uetz, *The inefficiency of Nash and subgame perfect equilibria for network routing*,
Mathematics of Operations Research 44(4), 2019, pp. 1286-1303,
https://doi.org/10.1287/moor.2018.0968; [JU19] is J. de Jong and M. Uetz, *The sequential price
of anarchy for affine congestion games with few players*, Operations Research Letters 47(2),
2019, pp. 133-139, https://doi.org/10.1016/j.orl.2019.01.008.

## The instances

All latencies below are `f_e(k) = a_e k + b_e` with the given `a_e = slope e`,
`b_e = intercept e`; every instance is valid (`Game.Valid`). Players and facilities are indexed
from `0`, and player `0` moves first. Every fact below was checked by enumerating all strategy
profiles of the sequential game (two players with two strategies each: `2 * 4 = 8` strategy
profiles).

* `gameA`: `f_0(k) = k`, `f_1(k) = k`, `f_2(k) = k + 1`; `Σ_0 = {{2}, {0}}`,
  `Σ_1 = {{0}, {1}}`. Optimum `2` at `({0}, {1})`. Its only SPE outcome is `({0}, {1})`, of cost
  `2`: player `1` answers `{0}` with `{1}`, so player `0` pays `1` at `{0}` against `2` at `{2}`.
  The profile `({2}, {0})`, of cost `3`, is a pure Nash equilibrium of the simultaneous game.
* `gameASwapped`: `gameA` with the two players swapped, `Σ_0 = {{0}, {1}}`, `Σ_1 = {{2}, {0}}`.
  Its SPE outcomes are `({1}, {0})`, of cost `2`, and `({0}, {2})`, of cost `3` (player `1` is
  indifferent after `{0}`, `2` against `2`, and player `0` then pays `1` either way).
* `gameB`: `f_0(k) = k`, `f_1(k) = 0`, `f_2(k) = 2k`; `Σ_0 = {{2}, {0}}`, `Σ_1 = {{0}, {1}}`.
  Optimum `1`. Player `1` strictly prefers `{1}` after every choice of player `0`, so the only SPE
  outcome is `({0}, {1})`, of cost `1`. The non-credible threat "`{0}` after `{0}`" would make
  `({2}, {1})`, of cost `2`, the outcome of a Nash equilibrium of the extensive form.
* `gameC`: `f_0(k) = k + 4`, `f_1(k) = 3k`, `f_2(k) = 2k`; `Σ_0 = {{2}, {1}}`,
  `Σ_1 = {{2}, {0}}`. Optimum `5` at `({1}, {2})`, which is its only SPE outcome; greedy
  (myopic) play gives `({2}, {2})`, of cost `8`.
* `gameD` (symmetric): two facilities, `f_0(k) = k + 1`, `f_1(k) = k`; `Σ_0 = Σ_1 = {{0}, {1}}`.
  Optimum `3`. Its SPE outcomes are `({0}, {1})` and `({1}, {0})`, of cost `3`, and `({1}, {1})`,
  of cost `4`; with a strict inequality in the definition it has no SPE.
* `gameE`: three facilities, `f_0(k) = 2`, `f_1(k) = k`, `f_2(k) = k + 1`;
  `Σ_0 = {{0, 1}, {1, 2}}`, `Σ_1 = {{1, 2}, {0, 2}}`. Optimum `7` at `({0, 1}, {0, 2})`. Player
  `1` is indifferent after either choice of player `0` (`4` against `4` after `{0, 1}`, `5`
  against `5` after `{1, 2}`). Its SPE outcomes are `({0, 1}, {0, 2})`, of cost `7`,
  `({0, 1}, {1, 2})`, of cost `8`, and `({1, 2}, {0, 2})`, of cost `9`; the last is supported by
  player `1` answering `{0, 1}` with `{1, 2}`, and it is not a pure Nash equilibrium (player `0`
  pays `4` there and `3` at `({0, 1}, {0, 2})`). The first two are pure Nash equilibria, so the
  worst outcome that is both an SPE outcome and a Nash equilibrium costs `8 = (8/7) * 7`.
* `gameF`: three facilities, `f_0(k) = k`, `f_1(k) = 2`, `f_2(k) = 2`; `Σ_0 = {{0}, {2}}`,
  `Σ_1 = {{1}}`. Optimum `3` at `({0}, {1})`, which is its only SPE outcome: player `1` has one
  strategy, and player `0` pays `1` at `{0}` against `2` at `{2}`. If player `1` could answer
  `{0}` with `{0}`, a set outside `Σ_1` (cost `2`, not more than `2` at `{1}`), player `0` would
  pay `2` either way, and `({2}, {1})`, of cost `4`, would be an outcome.
* `gameJU`: [JU19], Example 2: two players, three facilities, `f_0(k) = k`, `f_1(k) = k`,
  `f_2(k) = 2k` (the source's resources `1, 2, 3`, weights `β = 1, 1, 2`); player `0` (the
  source's player `1`) has `Σ_0 = {{0}, {1}}`, player `1` has `Σ_1 = {{1}, {2}}`. Optimum `2` at
  `({0}, {1})`; the worst SPE outcome is `({1}, {2})`, of cost `3`, so `SPoA = 3/2`.
* `gameG1`: one player, one facility, `f_0(k) = k`, `Σ_0 = {{0}}`. Its only SPE outcome and its
  only profile is `({0})`, of cost `1`.
* `privateLinks N`: `N` players, `N` facilities, `f_e(k) = k`, `Σ_i = {{i}}`: every player alone
  on a facility of its own. Its only profile is the outcome of an SPE and an optimum, of ratio
  `1 = N^0`.

## Misreadings

Each `distinguish` target rules out the misreading that its `note` names, numbered as in the
list of misreadings given for this challenge. The facts are stated through the challenge's own
definitions: `seqSumExceeds`, `IsSPEOutcome` and `IsSeqStrategy`, which its relation
`scaledSeqExceeds` is made of, and `HasPlayers`, the condition of `lower`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration

open LoopGT.AffineCongestion

/-- Instance A: `f_0(k) = k`, `f_1(k) = k`, `f_2(k) = k + 1`; `Σ_0 = {{2}, {0}}`,
`Σ_1 = {{0}, {1}}`. -/
abbrev gameA : Game where
  numPlayers := 2
  numFacilities := 3
  strategies := ![{{2}, {0}}, {{0}, {1}}]
  slope := fun _ => 1
  intercept := ![0, 0, 1]

/-- Instance A': instance A with the two players swapped, `Σ_0 = {{0}, {1}}`,
`Σ_1 = {{2}, {0}}`. -/
abbrev gameASwapped : Game where
  numPlayers := 2
  numFacilities := 3
  strategies := ![{{0}, {1}}, {{2}, {0}}]
  slope := fun _ => 1
  intercept := ![0, 0, 1]

/-- Instance B: `f_0(k) = k`, `f_1(k) = 0`, `f_2(k) = 2k`; `Σ_0 = {{2}, {0}}`,
`Σ_1 = {{0}, {1}}`. -/
abbrev gameB : Game where
  numPlayers := 2
  numFacilities := 3
  strategies := ![{{2}, {0}}, {{0}, {1}}]
  slope := ![1, 0, 2]
  intercept := fun _ => 0

/-- Instance C: `f_0(k) = k + 4`, `f_1(k) = 3k`, `f_2(k) = 2k`; `Σ_0 = {{2}, {1}}`,
`Σ_1 = {{2}, {0}}`. -/
abbrev gameC : Game where
  numPlayers := 2
  numFacilities := 3
  strategies := ![{{2}, {1}}, {{2}, {0}}]
  slope := ![1, 3, 2]
  intercept := ![4, 0, 0]

/-- Instance D, symmetric: `f_0(k) = k + 1`, `f_1(k) = k`; `Σ_0 = Σ_1 = {{0}, {1}}`. -/
abbrev gameD : Game where
  numPlayers := 2
  numFacilities := 2
  strategies := fun _ => {{0}, {1}}
  slope := fun _ => 1
  intercept := ![1, 0]

/-- Instance E: `f_0(k) = 2`, `f_1(k) = k`, `f_2(k) = k + 1`; `Σ_0 = {{0, 1}, {1, 2}}`,
`Σ_1 = {{1, 2}, {0, 2}}`. -/
abbrev gameE : Game where
  numPlayers := 2
  numFacilities := 3
  strategies := ![{{0, 1}, {1, 2}}, {{1, 2}, {0, 2}}]
  slope := ![0, 1, 1]
  intercept := ![2, 0, 1]

/-- Instance F: `f_0(k) = k`, `f_1(k) = 2`, `f_2(k) = 2`; `Σ_0 = {{0}, {2}}`, `Σ_1 = {{1}}`. -/
abbrev gameF : Game where
  numPlayers := 2
  numFacilities := 3
  strategies := ![{{0}, {2}}, {{1}}]
  slope := ![1, 0, 0]
  intercept := ![0, 2, 2]

/-- [JU19], Example 2: `f_0(k) = k`, `f_1(k) = k`, `f_2(k) = 2k`; `Σ_0 = {{0}, {1}}`,
`Σ_1 = {{1}, {2}}`. -/
abbrev gameJU : Game where
  numPlayers := 2
  numFacilities := 3
  strategies := ![{{0}, {1}}, {{1}, {2}}]
  slope := ![1, 1, 2]
  intercept := fun _ => 0

/-- One player, one facility, `f_0(k) = k`, `Σ_0 = {{0}}`. -/
abbrev gameG1 : Game where
  numPlayers := 1
  numFacilities := 1
  strategies := fun _ => {{0}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- `N` players, `N` facilities, `f_e(k) = k`, and each player `i` has the single strategy
`{i}`. -/
abbrev privateLinks (N : ℕ) : Game where
  numPlayers := N
  numFacilities := N
  strategies := fun i => {{i}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- `monotone`, lower side: `scaledSeqExceeds g G r` gets weaker as `r` decreases on valid
games, for every error `g`. -/
def Stmt_lowerMonotone : Prop :=
  ∀ (g : ℕ → ℝ) (G : Game), family.valid G → ∀ r r' : ℝ, r' ≤ r →
    scaledSeqExceeds g G r → scaledSeqExceeds g G r'

/-- `monotone`, upper side: the relation of `upper` is the same `scaledSeqExceeds g`, and it gets
weaker as `r` decreases on valid games, for every error `g`. -/
def Stmt_upperMonotone : Prop :=
  ∀ (g : ℕ → ℝ) (G : Game), family.valid G → ∀ r r' : ℝ, r' ≤ r →
    scaledSeqExceeds g G r → scaledSeqExceeds g G r'

/-- `floor`, upper side: no negative exponent is an upper bound. The games `privateLinks N`
attain the ratio `1 = N^0` for every `N` through the SPE in which each player plays its only
strategy, so they exceed `N^c * e^{g N}` once `N` is large, for every `c < 0` and every
`g = o(log N)`. The exponent `0` itself is not excluded by these games. -/
def Stmt_upperFloor : Prop :=
  ∀ c : Rat, c < 0 → ¬ upper c

/-- `ceiling`, lower side: no exponent above `1` is a lower bound, since the sequential price of
anarchy of a valid game with `n` players is at most `n` ([CJKU19], Section 6, the trivial bound):
in a subgame perfect equilibrium, player `i` pays at most what it would pay by switching to
`P_i`, at most `Σ_{e ∈ P_i} (a_e n + b_e) ≤ n c_i(P)`. -/
def Stmt_lowerCeiling : Prop :=
  ∀ c : Rat, 1 < c → ¬ lower c

/-- `known`: [JU19], Example 2, the instance of the lower bound of Theorem 1 (`SPoA = 3/2` for two
players), is a valid game with `2` players whose sequential price of anarchy is exactly `3/2`:
every value below `3/2` is exceeded, through the SPE outcome `({1}, {2})` of cost `3` and the
optimum `({0}, {1})` of cost `2`, and `3/2` is not. -/
def Stmt_knownTwoPlayers : Prop :=
  family.valid gameJU ∧ HasPlayers 2 gameJU ∧
    (∀ r : ℝ, r < 3 / 2 → seqSumExceeds gameJU r) ∧ ¬ seqSumExceeds gameJU (3 / 2)

/-- `distinguish`, misreading 1 (the pure Nash equilibria of the simultaneous game instead of the
SPE outcomes of the sequential game): in instance A, the pure Nash equilibrium `({2}, {0})` of
cost `3` gives `sumExceeds gameA 1`, while the only SPE outcome is the optimum, so the challenge's
relation does not exceed `1`. -/
def Stmt_nashNotSequential : Prop :=
  sumExceeds gameA 1 ∧ ¬ seqSumExceeds gameA 1

/-- `distinguish`, misreading 1, second reading (the worst case over profiles that are both SPE
outcomes and pure Nash equilibria): in instance E, the SPE outcome `({1, 2}, {0, 2})`, of cost
`9`, is not a pure Nash equilibrium and exceeds `8/7` against the optimum `({0, 1}, {0, 2})` of
cost `7`; the SPE outcomes that are Nash equilibria cost at most `8`, so they do not exceed
`8/7`. -/
def Stmt_notNashOutcome : Prop :=
  IsSPEOutcome gameE ![{1, 2}, {0, 2}] ∧ ¬ gameE.IsPureNash ![{1, 2}, {0, 2}] ∧
    seqSumExceeds gameE (8 / 7)

/-- `distinguish`, misreading 2, first half (optimality on the path of play only, a Nash
equilibrium of the extensive form): in instance B, player `1` strictly prefers `{1}` after every
choice of player `0`, so every SPE outcome is optimal and the relation does not exceed `1`; a
non-credible threat would make `({2}, {1})`, of cost `2`, an outcome. -/
def Stmt_subgamePerfect : Prop :=
  family.valid gameB ∧ ¬ seqSumExceeds gameB 1

/-- `distinguish`, misreading 2, second half (a strategy may choose a set of facilities outside
`Σ_i` at histories off the path of play): in instance F, the optimum `({0}, {1})` is an SPE
outcome and no SPE outcome exceeds `1`. If `IsSeqStrategy` required `S i h ∈ Σ_i` on the path
only, player `1` could answer `{0}` with `{0}` off the path, a weak best reply against its only
strategy `{1}` (`2` against `2`); player `0` would then be indifferent between `{0}` and `{2}`,
and the outcome `({2}, {1})`, of cost `4 > 1 * 3`, would exceed `1`. -/
def Stmt_offPathActions : Prop :=
  family.valid gameF ∧ IsSPEOutcome gameF ![{0}, {1}] ∧ ¬ seqSumExceeds gameF 1

/-- `distinguish`, misreading 3 (myopic or open-loop players, which do not anticipate their
successors): in instance C, the optimum `({1}, {2})` is an SPE outcome and no SPE outcome exceeds
`1`, while greedy play gives `({2}, {2})`, of cost `8 > (3/2) * 5`. -/
def Stmt_anticipation : Prop :=
  IsSPEOutcome gameC ![{1}, {2}] ∧ ¬ seqSumExceeds gameC 1

/-- `distinguish`, misreading 4 (every SPE, the best SPE, or one SPE fixed by tie-breaking,
instead of the worst SPE outcome): in instance D, the SPE outcome `({1}, {1})`, of cost `4`,
exceeds `1`, while `({0}, {1})` is also an SPE outcome and an optimum. -/
def Stmt_worstEquilibrium : Prop :=
  seqSumExceeds gameD 1 ∧ IsSPEOutcome gameD ![{0}, {1}] ∧
    ∀ P : gameD.Profile, gameD.IsProfile P → gameD.sumCost ![{0}, {1}] ≤ gameD.sumCost P

/-- `distinguish`, misreading 5 (a strict best-response inequality, under which games with ties
have no SPE): in instance D the profile `({1}, {1})` is an SPE outcome, player `1` being
indifferent after `{1}`, and in instance A the optimum `({0}, {1})` is one, player `1` being
indifferent after `{2}`; with a strict inequality neither game has an SPE. -/
def Stmt_weakInequality : Prop :=
  IsSPEOutcome gameD ![{1}, {1}] ∧ IsSPEOutcome gameA ![{0}, {1}]

/-- `distinguish`, misreading 6 (an optimum over all assignments instead of the pure profiles, or
a ratio with real division): the one-player game `gameG1` exceeds `r` exactly when `r < 1`; an
optimum `P = (∅)` of cost `0` would make it exceed every `r`. -/
def Stmt_profileOptimum : Prop :=
  ∀ r : ℝ, seqSumExceeds gameG1 r ↔ r < 1

/-- `distinguish`, misreading 7 (the order of moves reversed, strategies that read the actions of
successors, or the order chosen in the best way for each game): instance A, with its player `0`
first, does not exceed `1`; the same game with the other player first, `gameASwapped`, exceeds
`1` but not `3/2`. And a strategy of player `i` takes the same value on two histories that agree
on the players `0, ..., i - 1`. -/
def Stmt_orderOfMoves : Prop :=
  ¬ seqSumExceeds gameA 1 ∧ seqSumExceeds gameASwapped 1 ∧
    ¬ seqSumExceeds gameASwapped (3 / 2) ∧
    ∀ (G : Game) (S : SeqStrategy G), IsSeqStrategy G S →
      ∀ (i : Fin G.numPlayers) (h h' : G.Profile),
        (∀ j : Fin G.numPlayers, j < i → h j = h' j) → S i h = S i h'

/-- `distinguish`, misreading 8 (a family that fixes no number of players, or at most `N`
players, or counts facilities, or only symmetric or linear games, or the comparison the wrong
way round): no valid game of the class `HasPlayers 1` of `lower` exceeds a threshold
`1^r * e^{g 1} ≥ 1`; the valid `gameASwapped`, with `2` players and `3` facilities, neither
symmetric nor linear (`b_2 = 1`), is in the class `HasPlayers 2` and exceeds the threshold
`2^0 * e^0 = 1`; the one-player `gameG1` is not in `HasPlayers 2`; and `gameG1` does not exceed
`2`, which it would with the comparison reversed (`1 < 2 * 1`). -/
def Stmt_familyOfGames : Prop :=
  (∀ (g : ℕ → ℝ) (r : ℝ), 0 ≤ g 1 →
      ¬ LoopGT.Exceeds family (HasPlayers 1) (scaledSeqExceeds g) r) ∧
    family.valid gameASwapped ∧ HasPlayers 2 gameASwapped ∧
    gameASwapped.numFacilities = 3 ∧ ¬ gameASwapped.IsSymmetric ∧
    gameASwapped.intercept 2 ≠ 0 ∧ scaledSeqExceeds (fun _ => 0) gameASwapped 0 ∧
    ¬ HasPlayers 2 gameG1 ∧ ¬ seqSumExceeds gameG1 2

end LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration
