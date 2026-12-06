module

public import LoopGT.Domains.AffineCongestion.Challenges.MaxCostStrategySize

/-!
# Calibration of the challenge `max_cost_strategy_size`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/affine_congestion/challenges/max_cost_strategy_size/calibration.json` lists names one
`Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only, from the challenge, the Setup, the Core
and libraries.

## The instances

All latencies below are `f_e(k) = a_e k + b_e` with the given `a_e = slope e`,
`b_e = intercept e`; every instance is valid (`Game.Valid`). Players and facilities are indexed
from `0`.

* `gameG1`: one player, one facility, `f_0(k) = k`, `Σ_0 = {{0}}`. Its only profile `({0})` is a
  pure Nash equilibrium with `Max = 1`, so `maxExceeds gameG1 t ↔ t < 1`.
* `gameG3`: three players, three facilities, `f_e(k) = k`, `Σ_0 = Σ_1 = {{0}, {1}}`,
  `Σ_2 = {{1}, {2}}`. Every strategy has one facility and the game is not symmetric. Of its 8
  profiles exactly three are pure Nash equilibria: `({0},{0},{1})`, costs `(2, 2, 1)`, and
  `({0},{1},{2})`, `({1},{0},{2})`, costs `(1, 1, 1)`. Hence `Max(A) / min_P Max(P) = 2` and
  `Sum(A) / min_P Sum(P) = 5/3` at the worst equilibrium, so `maxExceeds gameG3 (9/5)` and
  `¬ sumExceeds gameG3 (9/5)`.
* `gamePair`: one player, two facilities, `f_e(k) = k`, `Σ_0 = {{0, 1}}`: a strategy of two
  facilities.
* `gameTwoLinks`: one player, two facilities, `f_e(k) = k`, `Σ_0 = {{0}, {1}}`.
* `gameSlowLink`: one player, two facilities, `f_0(k) = k`, `f_1(k) = 2k`, `Σ_0 = {{0}, {1}}`.
  The profile `({1})` costs `2` against `1` for `({0})`, but it is not a pure Nash equilibrium.
* `gameIntercept` (`f_0(k) = k + 1`) and `gameConstant` (`f_0(k) = 1`): one player, one facility,
  `Σ_0 = {{0}}`.
* `privateLinks N`: `N` players, `N` facilities, `f_e(k) = k`, `Σ_i = {{i}}`: every player alone on
  a facility of its own. Its only profile is a pure Nash equilibrium and an optimum, of ratio
  `1 = N^0`.
* `emptyStrategy`: one player, one facility, `Σ_0 = {∅}`: the class of size `s = 0` is not empty.
* `ck05K2`: the instance of [CK05], Theorem 6 (Theorem 5 of the authors' version), at `k = 2`:
  `N = k^2 - k + 1 = 3` players, `kN = 6` facilities `f_{i,ℓ}` (`i = 1, 2, 3`, `ℓ = 1, 2`), here
  numbered `2(i - 1) + (ℓ - 1)`, `f_e(k) = k`, `Σ_1 = {P_1}`, `Σ_i = {P_i, A_i}` for `i > 1`, with
  `P_i = {f_{i,1}, f_{i,2}}`. The source writes `A_i = {f_{1,⌈(i-1)/k⌉}}`, which puts both other
  players on `f_{1,1}` and is then not an equilibrium (player 2 pays `3` there and `2` on `P_2`);
  its text (each other player pays `k`, player 1 pays `k^2`, and `A` is an equilibrium) needs
  `k - 1` players on each facility of `P_1`, that is `A_i = {f_{1,⌈(i-1)/(k-1)⌉}}`, which is
  what `ck05K2` uses: `A_2 = {f_{1,1}}`, `A_3 = {f_{1,2}}`. At `A = (P_1, A_2, A_3)` the costs are
  `(4, 2, 2)`, at `P = (P_1, P_2, P_3)` they are `(2, 2, 2)`: the ratio `k = 2` of the source.

## Misreadings

Each `distinguish` target rules out the misreading that its `note` names, numbered as in the
list of misreadings given for this challenge. The challenge asks for an exponent of `N` (its
docstring), so the facts are stated through its own definitions, at small `N`:
`StrategySizeAtMost s`, the condition of `upper`; `SizeClass s N`, the condition of `lower`; and
`scaledMaxExceeds`, the relation of both sides. A fact about the class of a side is stated through
that side's own predicate, never by writing its condition again, so that a change to the
condition of `lower` or of `upper` changes the target too.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.MaxCostStrategySize.Calibration

open LoopGT.AffineCongestion

/-- `G₁`: one player, one facility, `f_0(k) = k`, `Σ_0 = {{0}}`. -/
abbrev gameG1 : Game where
  numPlayers := 1
  numFacilities := 1
  strategies := fun _ => {{0}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- `G₃`: three players, three facilities, `f_e(k) = k`, `Σ_0 = Σ_1 = {{0}, {1}}`,
`Σ_2 = {{1}, {2}}`. -/
abbrev gameG3 : Game where
  numPlayers := 3
  numFacilities := 3
  strategies := ![{{0}, {1}}, {{0}, {1}}, {{1}, {2}}]
  slope := fun _ => 1
  intercept := fun _ => 0

/-- One player, two facilities, `f_e(k) = k`, `Σ_0 = {{0, 1}}`. -/
abbrev gamePair : Game where
  numPlayers := 1
  numFacilities := 2
  strategies := fun _ => {{0, 1}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- One player, two facilities, `f_e(k) = k`, `Σ_0 = {{0}, {1}}`. -/
abbrev gameTwoLinks : Game where
  numPlayers := 1
  numFacilities := 2
  strategies := fun _ => {{0}, {1}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- One player, two facilities, `f_0(k) = k`, `f_1(k) = 2k`, `Σ_0 = {{0}, {1}}`. -/
abbrev gameSlowLink : Game where
  numPlayers := 1
  numFacilities := 2
  strategies := fun _ => {{0}, {1}}
  slope := ![1, 2]
  intercept := fun _ => 0

/-- One player, one facility, `f_0(k) = k + 1`, `Σ_0 = {{0}}`. -/
abbrev gameIntercept : Game where
  numPlayers := 1
  numFacilities := 1
  strategies := fun _ => {{0}}
  slope := fun _ => 1
  intercept := fun _ => 1

/-- One player, one facility, `f_0(k) = 1`, `Σ_0 = {{0}}`. -/
abbrev gameConstant : Game where
  numPlayers := 1
  numFacilities := 1
  strategies := fun _ => {{0}}
  slope := fun _ => 0
  intercept := fun _ => 1

/-- `N` players, `N` facilities, `f_e(k) = k`, and each player `i` has the single strategy
`{i}`. -/
abbrev privateLinks (N : ℕ) : Game where
  numPlayers := N
  numFacilities := N
  strategies := fun i => {{i}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- One player, one facility, `f_0(k) = k`, and the single strategy `∅`. -/
abbrev emptyStrategy : Game where
  numPlayers := 1
  numFacilities := 1
  strategies := fun _ => {∅}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- The instance of [CK05], Theorem 6 (Theorem 5 of the authors' version), at `k = 2`, with
`A_i = {f_{1,⌈(i-1)/(k-1)⌉}}` (module docstring): player `0` has `P_1 = {0, 1}` only, player `1`
has `P_2 = {2, 3}` and `A_2 = {0}`, player `2` has `P_3 = {4, 5}` and `A_3 = {1}`, and
`f_e(k) = k`. -/
abbrev ck05K2 : Game where
  numPlayers := 3
  numFacilities := 6
  strategies := ![{{0, 1}}, {{2, 3}, {0}}, {{4, 5}, {1}}]
  slope := fun _ => 1
  intercept := fun _ => 0

/-- `monotone`, lower side: `scaledMaxExceeds g G r` gets weaker as `r` decreases on valid
games, for every error `g`. -/
def Stmt_lowerMonotone : Prop :=
  ∀ (g : ℕ → ℝ) (G : Game), family.valid G → ∀ r r' : ℝ, r' ≤ r →
    scaledMaxExceeds g G r → scaledMaxExceeds g G r'

/-- `monotone`, upper side: the relation of `upper` is the same `scaledMaxExceeds g`, and it gets
weaker as `r` decreases on valid games, for every error `g`. -/
def Stmt_upperMonotone : Prop :=
  ∀ (g : ℕ → ℝ) (G : Game), family.valid G → ∀ r r' : ℝ, r' ≤ r →
    scaledMaxExceeds g G r → scaledMaxExceeds g G r'

/-- `floor`, upper side: no negative exponent is an upper bound. The games `privateLinks N`,
which have strategies of size `1` and attain the ratio `1 = N^0` for every `N`, exceed
`N^c * e^{g N}` once `N` is large, for every `c < 0` and every `g = o(log N)`. The exponent `0`
itself is not excluded: `upper 0` is a possible answer to the question (the challenge's
docstring). -/
def Stmt_upperFloor : Prop :=
  ∀ c : Rat, c < 0 → ¬ upper c

/-- `baseline`, lower side: the published exponent `lowerBaseline = 0` (Gairing et al., Theorem
3.1, `PoA(N, 1) = Ω(log N / log log N)`) holds in the form of `lower`, at size `s = 1` and with
the constant error `g = -1`, which is `o(log N)`: for every `N ≥ 1`, every threshold
`N^b * e^{-1}` with `b < 0` is exceeded by a valid game with `N` players and strategies of one
facility. The error matters at `N = 1`, where no game exceeds a threshold `≥ 1`
(`Stmt_playersFixed`), so `g = 0` would not do. The target proves the exponent `0` from the
trivial ratio `1 = N^0`, which `privateLinks N` attains, not from the construction of Gairing et
al., which gives the same exponent with a ratio that grows with `N`. -/
def Stmt_lowerBaselineHolds : Prop :=
  IsLittleOLog (fun _ => -1) ∧
    ∀ N : ℕ, 1 ≤ N →
      LoopGT.ExceedsInLimit family
        (SizeClass 1 N) (scaledMaxExceeds fun _ => -1) lowerBaseline

/-- `known`: the instance of [CK05], Theorem 6, at `k = 2` is valid, is in the class
`StrategySizeAtMost 2` of `upper` and in the class `SizeClass 2 3` of `lower` (`N = 3` players,
strategies of at most `2` facilities), and has the ratio `k = 2`: every value below `2` is
exceeded, through `A = (P_1, A_2, A_3)` and `P = (P_1, P_2, P_3)`. -/
def Stmt_knownSqrtInstance : Prop :=
  family.valid ck05K2 ∧ StrategySizeAtMost 2 ck05K2 ∧ SizeClass 2 3 ck05K2 ∧
    ∀ r : ℝ, r < 2 → maxExceeds ck05K2 r

/-- `distinguish`, misreading 1 (the number of players left free): in the class `SizeClass s 1`
of `lower`, with the number of players fixed at `N = 1`, no valid game of any size `s` exceeds a
threshold `1^r * e^{g 1} ≥ 1`, since a single player's equilibrium costs at most any other
profile; with the number of players free, the class of size `1` contains `gameG3`, which exceeds
the threshold `3^0 * e^0 = 1`. If `SizeClass` dropped `G.numPlayers = N`, `gameG3` would be in
`SizeClass s 1` for every `s ≥ 1` and the first conjunct would fail. -/
def Stmt_playersFixed : Prop :=
  (∀ (s : ℕ) (g : ℕ → ℝ) (r : ℝ), 0 ≤ g 1 →
      ¬ LoopGT.Exceeds family (SizeClass s 1) (scaledMaxExceeds g) r) ∧
    LoopGT.Exceeds family (StrategySizeAtMost 1) (scaledMaxExceeds fun _ => 0) 0

/-- `distinguish`, misreading 2 (at least `s`, or exactly `s`, facilities): the size condition is
monotone in `s`, `gameG3` (all strategies of size `1`) satisfies it for `s = 1` and for `s = 2`,
and the valid `gamePair` (a strategy of size `2`) does not satisfy it for `s = 1`. -/
def Stmt_sizeAtMost : Prop :=
  (∀ (s s' : ℕ) (G : Game), s ≤ s' → StrategySizeAtMost s G → StrategySizeAtMost s' G) ∧
    StrategySizeAtMost 1 gameG3 ∧ StrategySizeAtMost 2 gameG3 ∧
    family.valid gamePair ∧ ¬ StrategySizeAtMost 1 gamePair

/-- `distinguish`, misreading 3 (the bound on the number of strategies, on the number of
facilities, on the facilities a player may use, or `N` read as facilities): `gameG3` satisfies
the size condition for `s = 1` and exceeds `9/5`, although player `0` has two strategies, the
game has three facilities and player `0` may use two; and the class `SizeClass 1 1` of `lower`
(`s = 1`, `N = 1`) contains the valid `gameTwoLinks`, which has one player and two facilities,
so `N` counts players, not facilities. -/
def Stmt_sizeOfStrategy : Prop :=
  StrategySizeAtMost 1 gameG3 ∧ maxExceeds gameG3 (9 / 5) ∧
    1 < (gameG3.strategies 0).card ∧ 1 < gameG3.numFacilities ∧
    1 < ((gameG3.strategies 0).biUnion id).card ∧
    family.valid gameTwoLinks ∧ SizeClass 1 1 gameTwoLinks ∧ gameTwoLinks.numFacilities = 2

/-- `distinguish`, misreading 4 (latencies restricted to `f_e(k) = k` or to `b_e = 0`): the
class `StrategySizeAtMost 1` of `upper` and the class `SizeClass 1 1` of `lower` (`s = 1`,
`N = 1`) both contain the valid games `gameIntercept` (`f_0(k) = k + 1`) and `gameConstant`
(`f_0(k) = 1`), each with `b_0 ≠ 0` and so outside both restrictions, and `gameConstant` also
with `a_0 = 0`. -/
def Stmt_affineLatencies : Prop :=
  family.valid gameIntercept ∧ StrategySizeAtMost 1 gameIntercept ∧
    SizeClass 1 1 gameIntercept ∧ gameIntercept.intercept 0 ≠ 0 ∧
    family.valid gameConstant ∧ StrategySizeAtMost 1 gameConstant ∧
    SizeClass 1 1 gameConstant ∧ gameConstant.intercept 0 ≠ 0 ∧ gameConstant.slope 0 = 0

/-- `distinguish`, misreading 5 (the sum social cost instead of the maximum): `gameG3` exceeds
the threshold `3^0 * e^{log (9/5)} = 9/5` in the challenge's relation, whose worst equilibrium has
`Max = 2` against an optimum of `1`, but does not exceed `9/5` for the sum, `5` against an
optimum of `3`. -/
def Stmt_maxNotSum : Prop :=
  scaledMaxExceeds (fun _ => Real.log (9 / 5)) gameG3 0 ∧ ¬ sumExceeds gameG3 (9 / 5)

/-- `distinguish`, misreading 6 (symmetric games only, or the parallel-links model in which every
player may use every link): the valid `gameG3`, with `N = 3` players and strategies of one
facility, is in the class `StrategySizeAtMost 1` of `upper` and in the class `SizeClass 1 3` of
`lower` (`s = 1`, `N = 3`), is not symmetric, and exceeds `9/5`. -/
def Stmt_asymmetric : Prop :=
  family.valid gameG3 ∧ StrategySizeAtMost 1 gameG3 ∧ SizeClass 1 3 gameG3 ∧
    ¬ gameG3.IsSymmetric ∧ maxExceeds gameG3 (9 / 5)

/-- `distinguish`, misreading 7 (an `exceeds` relation that departs from `maxExceeds`: a weak
inequality, an optimum `P` that need not be a profile, an `A` that need not be an equilibrium):
`gameG1` exceeds the challenge's threshold `1^r * e^{g 1}` exactly when it is below `1`, so not
at `1` (a weak inequality would) and not at every threshold (an optimum `P = (∅)` of cost `0`
would); and `gameSlowLink`, whose only equilibrium `({0})` is optimal, does not exceed the
threshold `1^0 * e^0 = 1`, which the profile `({1})` of cost `2` would if `A` need not be an
equilibrium. -/
def Stmt_exceedsRelation : Prop :=
  (∀ (g : ℕ → ℝ) (r : ℝ), scaledMaxExceeds g gameG1 r ↔ g 1 < 0) ∧
    ¬ scaledMaxExceeds (fun _ => 0) gameSlowLink 0

/-- `distinguish`, misreading 8 (`N = 0` or `s = 0` admitted): no valid game has `0` players; for
every `N ≥ 1` and `s ≥ 1` the class `SizeClass s N` of `lower` has a valid game; for every `s`,
`s = 0` included, the class `StrategySizeAtMost s` of `upper` has one, so `upper` is not vacuous;
and the size `s = 0` cannot give a solution of `lower`, since no valid game of `SizeClass 0 N`,
whose strategies are all empty, exceeds any threshold. -/
def Stmt_parameters : Prop :=
  ¬ LoopGT.Witness family (fun G : Game => G.numPlayers = 0) ∧
    (∀ s N : ℕ, 1 ≤ s → 1 ≤ N →
      LoopGT.Witness family (SizeClass s N)) ∧
    (∀ s : ℕ, LoopGT.Witness family (StrategySizeAtMost s)) ∧
    ∀ (g : ℕ → ℝ) (c : ℝ), ¬ ∀ N : ℕ, 1 ≤ N →
      LoopGT.ExceedsInLimit family (SizeClass 0 N) (scaledMaxExceeds g) c

end LoopGT.AffineCongestion.Challenges.MaxCostStrategySize.Calibration
