module

public import LoopGT.Domains.AffineCongestion.Challenges.MaxCostSqrtConstant

/-!
# Calibration of the challenge `max_cost_sqrt_constant`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/affine_congestion/challenges/max_cost_sqrt_constant/calibration.json` lists names one
`Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only, from the challenge, the Setup, the Core
and libraries.

## The instances

All latencies below are `f_e(k) = a_e k + b_e` with the given `a_e = slope e`,
`b_e = intercept e`; every instance is valid (`Game.Valid`). Players and facilities are indexed
from `0`.

Two are the construction of [CK05] (G. Christodoulou and E. Koutsoupias, *The price of anarchy of
finite congestion games*, STOC 2005, https://doi.org/10.1145/1060590.1060600), Theorem 6 of the
proceedings (Theorem 5 of the authors' version), with every latency `f_e(k) = k`. For `k ≥ 2` it
has `N = k^2 - k + 1` players and `kN` facilities `f_{i,ℓ}` (`i = 1, ..., N`, `ℓ = 1, ..., k`),
numbered here `k(i - 1) + (ℓ - 1)`. Player `1` has the single strategy
`P_1 = {f_{1,1}, ..., f_{1,k}}`; player `i > 1` has `P_i = {f_{i,1}, ..., f_{i,k}}` and the
singleton `A_i = {f_{1,⌈(i-1)/(k-1)⌉}}`. The source prints `⌈(i-1)/k⌉`, which puts `k` players on
`f_{1,1}` and gives no equilibrium; its text (every other player pays `k`, player `1` pays `k^2`,
`A` is an equilibrium) needs `k - 1` players on each facility of `P_1`, which is what is used
here. At `A = (P_1, A_2, ..., A_N)` player `1` pays `k^2` and every other player `k`, which is
also what it pays on `P_i`; at `P = (P_1, ..., P_N)` every player pays `k`.

* `gameG2`, `k = 2`: `N = 3` players, `6` facilities, `Σ_0 = {{0, 1}}`, `Σ_1 = {{2, 3}, {0}}`,
  `Σ_2 = {{4, 5}, {1}}`. Its four profiles are all pure Nash equilibria, with
  `Max = 2, 3, 3, 4`, and every profile has `Max ≥ 2` (player `0` pays at least `2`), so its
  ratio is exactly `2`: `maxExceeds gameG2 r ↔ r < 2`. At the worst equilibrium `A`, the costs
  are `(4, 2, 2)`, `Sum(A) = 8`, against `Sum(P) = 6` at the optimum, a sum ratio of `4/3`. The
  optimum `P`, costs `(2, 2, 2)`, is itself an equilibrium.
* `gameG3`, `k = 3`: `N = 7` players, `21` facilities, `Σ_0 = {{0, 1, 2}}` and, for player
  `p = 1, ..., 6`, `Σ_p = {{3p, 3p + 1, 3p + 2}, {⌈p/2⌉ - 1}}`. At `A` the costs are
  `(9, 3, ..., 3)`, at `P` all `3`: `maxExceeds gameG3 r` for every `r < 3`. Player `0` has one
  strategy and player `1` two, so the game is not symmetric.
* `gameConstant`: one player, one facility, `f_0(k) = 1` (`a_0 = 0`, `b_0 = 1`), `Σ_0 = {{0}}`:
  a valid game outside every restriction of the latencies to `f_e(k) = k`, `b_e = 0` or
  `a_e > 0`.

## Misreadings

Each `distinguish` target rules out the misreading that its `note` names, numbered as in the
list of misreadings given for this challenge. The challenge asks for an asymptotic constant, so
no finite set of games decides a side; the targets therefore state either a fact about a small
instance through the challenge's own relation `scaledMaxExceeds`, or the form of a side through
`lower` or `upper` themselves (`Stmt_singleInstance`, `Stmt_fixedN`, `Stmt_everyN`), so that a
change to a side's condition, error term or quantifiers changes the target too.

The three targets on the sides as a whole, `Stmt_upperFloor`, `Stmt_lowerCeiling` and
`Stmt_lowerBaselineHolds`, need the whole family of [CK05]'s construction (and, for the last,
its padding with players that pay nothing), since the error term `g = o(√N)` absorbs any finite
set of games. The domain already proves the construction (`Stmt_maxLowerBound`) and the upper
bound `Max(A) ≤ (1 + √(5N/2)) Max(P)` of [CK05], Theorem 5.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.MaxCostSqrtConstant.Calibration

open LoopGT.AffineCongestion

/-- `G₂`: the instance of [CK05], Theorem 6, at `k = 2` (module docstring): player `0` has
`P_1 = {0, 1}` only, player `1` has `P_2 = {2, 3}` and `A_2 = {0}`, player `2` has
`P_3 = {4, 5}` and `A_3 = {1}`, and `f_e(k) = k`. -/
abbrev gameG2 : Game where
  numPlayers := 3
  numFacilities := 6
  strategies := ![{{0, 1}}, {{2, 3}, {0}}, {{4, 5}, {1}}]
  slope := fun _ => 1
  intercept := fun _ => 0

/-- `G₃`: the instance of [CK05], Theorem 6, at `k = 3` (module docstring): player `0` has
`P_1 = {0, 1, 2}` only; player `p = 1, ..., 6` has `P_{p+1} = {3p, 3p + 1, 3p + 2}` and
`A_{p+1} = {⌈p/2⌉ - 1}`, so two players on each facility of `P_1`; and `f_e(k) = k`. -/
abbrev gameG3 : Game where
  numPlayers := 7
  numFacilities := 21
  strategies := ![{{0, 1, 2}}, {{3, 4, 5}, {0}}, {{6, 7, 8}, {0}}, {{9, 10, 11}, {1}},
    {{12, 13, 14}, {1}}, {{15, 16, 17}, {2}}, {{18, 19, 20}, {2}}]
  slope := fun _ => 1
  intercept := fun _ => 0

/-- One player, one facility, `f_0(k) = 1` (slope `0`, intercept `1`), `Σ_0 = {{0}}`. -/
abbrev gameConstant : Game where
  numPlayers := 1
  numFacilities := 1
  strategies := fun _ => {{0}}
  slope := fun _ => 0
  intercept := fun _ => 1

/-- `monotone`, lower side: `scaledMaxExceeds g G r` gets weaker as `r` decreases on valid
games, for every error term `g`. -/
def Stmt_lowerMonotone : Prop :=
  ∀ (g : ℕ → ℝ) (G : Game), family.valid G → ∀ r r' : ℝ, r' ≤ r →
    scaledMaxExceeds g G r → scaledMaxExceeds g G r'

/-- `monotone`, upper side: the relation of `upper` is the same `scaledMaxExceeds g`, and it gets
weaker as `r` decreases on valid games, for every error term `g`. -/
def Stmt_upperMonotone : Prop :=
  ∀ (g : ℕ → ℝ) (G : Game), family.valid G → ∀ r r' : ℝ, r' ≤ r →
    scaledMaxExceeds g G r → scaledMaxExceeds g G r'

/-- `floor`, upper side: no constant below `1` is an upper bound. [CK05], Theorem 6, gives for
every `k ≥ 2` a valid game with `N_k = k^2 - k + 1` players and ratio `k`
(`Stmt_maxLowerBound` of the domain), and `k / √N_k → 1`; so for `c < 1` and every
`g = o(√N)` the game exceeds `c * √N_k + g N_k` once `k` is large. The constant `1` itself is not
excluded: `upper 1` may be the answer to the question. -/
def Stmt_upperFloor : Prop :=
  ∀ c : Rat, (c : ℝ) < lowerBaseline → ¬ upper c

/-- `ceiling`, lower side: no constant above `upperBaseline = √(5/2)` is a lower bound. By
[CK05], Theorem 5, every pure Nash equilibrium `A` and profile `P` of a valid game with `N`
players satisfy `Max(A) ≤ (1 + √(5N/2)) Max(P)`, and for `√(5/2) < b < c` and `g = o(√N)` the
threshold `b * √N + g N` is above `1 + √(5N/2)` once `N` is large. -/
def Stmt_lowerCeiling : Prop :=
  ∀ c : Rat, upperBaseline < (c : ℝ) → ¬ lower c

/-- `baseline`, lower side: the published constant `lowerBaseline = 1` holds in the form of
`lower`, for every number of players `N ≥ 1`, not only along [CK05]'s `N = k^2 - k + 1`. For
`k^2 - k + 1 ≤ N < k^2 + k + 1` and `k ≥ 2`, [CK05]'s game with `k` padded with
`N - (k^2 - k + 1)` players whose only strategy is a facility of their own with `f(k) = 0` has
`N` players and ratio `k`, and `|k - √N| ≤ 1`; so the error term `g N = k - √N` (and
`g N = -√N` for `N = 1, 2`) is `o(√N)`. (`lower 1` itself is false, since `lower` asks for a
constant strictly above the baseline.) -/
def Stmt_lowerBaselineHolds : Prop :=
  ∃ g : ℕ → ℝ, IsLittleOSqrt g ∧
    ∀ N : ℕ, 1 ≤ N →
      LoopGT.ExceedsInLimit family (fun G : Game => G.numPlayers = N) (scaledMaxExceeds g)
        lowerBaseline

/-- `known`: the instance of [CK05], Theorem 6, at `k = 2` is valid, has `N = 3` players, and has
ratio exactly `k = 2`: every value below `2` is exceeded, through `A = (P_1, A_2, A_3)` and
`P = (P_1, P_2, P_3)`, and `2` is not. -/
def Stmt_knownCK05K2 : Prop :=
  family.valid gameG2 ∧ gameG2.numPlayers = 3 ∧
    (∀ r : ℝ, r < 2 → maxExceeds gameG2 r) ∧ ¬ maxExceeds gameG2 2

/-- `distinguish`, misreading 1 (one instance at a small `N` raises the constant): `G₂`, with
`3` players, exceeds `(11/10) * √3` (as `(11/10)^2 * 3 < 4`), so under that misreading it would
show `c ≥ 11/10`; but `lower c` is unchanged if the games with fewer than `N₀` players are
removed, for every `N₀ ≥ 1`: it says exactly that `c > 1` and that, with some `g = o(√N)`, every
`b < c` is exceeded at the threshold `b * √N + g N` by a valid game with exactly `N` players, for
every `N ≥ N₀`. -/
def Stmt_singleInstance : Prop :=
  scaledMaxExceeds (fun _ => 0) gameG2 (11 / 10) ∧
    ∀ N₀ : ℕ, 1 ≤ N₀ → ∀ c : Rat,
      (lower c ↔ (lowerBaseline < (c : ℝ) ∧ ∃ g : ℕ → ℝ, IsLittleOSqrt g ∧
        ∀ N : ℕ, N₀ ≤ N → ∀ b : ℝ, b < (c : ℝ) →
          ∃ G : Game, family.valid G ∧ G.numPlayers = N ∧ scaledMaxExceeds g G b))

/-- `distinguish`, misreading 2 (the upper side without the error term): `G₂` exceeds `1 * √3`
with no error term, so the uniform form `PoA(N) ≤ 1 * √N` is already false at `N = 3`; but `G₂`
does not exceed `1 * √3 + 1`, with the error term `g = 1`, which is `o(√N)`, so `G₂` leaves the
constant `1` open in the challenge's form. And [CK05], Theorem 5, `Max(A) ≤ (1 + √(5N/2))
Max(P)`, gives the baseline `√(5/2)` in the challenge's form with that same `g = 1`: no valid
game exceeds `√(5/2) * √N + 1`. The conjunct `Witness`, that some valid game exists, keeps that
last conjunct from holding vacuously (`AGENTS.md`, rule 2). This target tests the relation
`scaledMaxExceeds` and the baseline, not `upper`, which it does not mention: the error term of
`upper` itself is tested by `Stmt_fixedN`, whose right side carries `∃ g, IsLittleOSqrt g`. -/
def Stmt_errorTerm : Prop :=
  scaledMaxExceeds (fun _ => 0) gameG2 1 ∧ ¬ scaledMaxExceeds (fun _ => 1) gameG2 1 ∧
    IsLittleOSqrt (fun _ => 1) ∧ LoopGT.Witness family (fun _ => True) ∧
    LoopGT.NeverExceeds family (fun _ => True) (scaledMaxExceeds fun _ => 1) upperBaseline

/-- `distinguish`, misreading 3 (one fixed `N`, or the unnormalised ratio at one `N`): `upper c`
is unchanged if the games with fewer than `N₀` players are removed, for every `N₀`: it says
exactly that `c < √(5/2)` and that, with some `g = o(√N)`, no valid game with at least `N₀`
players exceeds `c * √N + g N`. So the value of the ratio at one `N`, such as `2` at `N = 3`
(`Stmt_knownCK05K2`), or at any finite set of `N`, decides nothing; `Stmt_singleInstance` says
the same of `lower`. The first conjunct, `Witness`, that some valid game exists, keeps the
`LowersUpperBound` of `upper` from holding vacuously (`AGENTS.md`, rule 2). -/
def Stmt_fixedN : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    ∀ (N₀ : ℕ) (c : Rat),
      (upper c ↔ ((c : ℝ) < upperBaseline ∧ ∃ g : ℕ → ℝ, IsLittleOSqrt g ∧
        ∀ G : Game, family.valid G → N₀ ≤ G.numPlayers → ¬ scaledMaxExceeds g G c))

/-- `distinguish`, misreading 4 (`Nat.sqrt`, or the square root of the number of facilities or
of the size of a strategy): `G₂` has `3` players, `6` facilities, strategies of at most `2`
facilities and ratio `2`. It does not exceed `(6/5) * √3`, as `(6/5)^2 * 3 ≥ 4`, although
`(6/5) * Nat.sqrt 3 = 6/5` and `(6/5) * √2` are below `2`; and it exceeds `1 * √3`, although
`√6` is above `2`. -/
def Stmt_realSqrt : Prop :=
  ¬ scaledMaxExceeds (fun _ => 0) gameG2 (6 / 5) ∧ scaledMaxExceeds (fun _ => 0) gameG2 1

/-- `distinguish`, misreading 5 (the sum social cost): `G₃` exceeds the threshold
`0 * √7 + 5/2` in the challenge's relation, as `Max(A) = 9 > 5/2 * 3`, while no valid game has
a sum ratio above `5/2` ([CK05], Theorem 1, the domain's `Stmt_sumUpperBound`), so under the sum
reading the ratio is bounded and the constant is `0`. -/
def Stmt_maxNotSum : Prop :=
  scaledMaxExceeds (fun _ => 5 / 2) gameG3 0 ∧
    ∀ G : Game, family.valid G → ¬ sumExceeds G (5 / 2)

/-- `distinguish`, misreading 6 (symmetric games only, or latencies restricted to `f_e(k) = k`,
`b_e = 0` or `a_e > 0`): `G₃` is valid, has `7` players, is not symmetric and exceeds the
threshold `0 * √7 + 5/2`, which no valid symmetric game exceeds ([CK05], Theorem 7, the
domain's `Stmt_symmetricMaxUpperBound`); the one-player game `gameConstant`, with `a_0 = 0` and
`b_0 = 1`, is valid; and `upper c` gives one error term `g = o(√N)` that keeps every valid game,
these two included, at or below the threshold `c * √n + g n`. The last conjunct needs its
hypothesis: for `c < 1` no such `g` exists (`Stmt_upperFloor`), and under the symmetric reading
`upper (1/2)` would hold (every symmetric game has ratio at most `5/2`, so `g = 5/2` serves),
while the games of [CK05], Theorem 6, with ratio `k` at `N = k^2 - k + 1` players, leave no
`g = o(√N)` that keeps every valid game below `(1/2) * √n + g n`. `Stmt_fixedN` states
the class of `upper` in full, and `Stmt_singleInstance` the class of `lower`, as every valid game
(with `N` players). -/
def Stmt_allGames : Prop :=
  family.valid gameG3 ∧ gameG3.numPlayers = 7 ∧ ¬ gameG3.IsSymmetric ∧
    scaledMaxExceeds (fun _ => 5 / 2) gameG3 0 ∧
    (∀ G : Game, family.valid G → G.IsSymmetric → ¬ maxExceeds G (5 / 2)) ∧
    family.valid gameConstant ∧ gameConstant.slope 0 = 0 ∧ gameConstant.intercept 0 = 1 ∧
    ∀ c : Rat, upper c → ∃ g : ℕ → ℝ, IsLittleOSqrt g ∧
      (∀ G : Game, family.valid G → ¬ scaledMaxExceeds g G c) ∧
      ¬ scaledMaxExceeds g gameG3 c ∧ ¬ scaledMaxExceeds g gameConstant c

/-- `distinguish`, misreading 7 (every equilibrium, or the best one, in place of some
equilibrium): `G₂` exceeds the threshold `0 * √3 + 3/2` in the challenge's relation, through its
worst equilibrium `A`, of `Max(A) = 4`, while its optimum, `Max = 2`, is also a pure Nash
equilibrium, and its ratio to every profile is at most `3/2`. -/
def Stmt_someEquilibrium : Prop :=
  scaledMaxExceeds (fun _ => 3 / 2) gameG2 0 ∧
    ∃ A : gameG2.Profile, gameG2.IsPureNash A ∧
      ∀ P : gameG2.Profile, gameG2.IsProfile P → gameG2.maxCost A ≤ 3 / 2 * gameG2.maxCost P

/-- `distinguish`, misreading 8 (the lower side along infinitely many `N`, or along
`N = k^2 - k + 1`, in place of every large `N`): `lower c` gives one error term `g = o(√N)` with
which every `b < c` is exceeded by a valid game with exactly `N` players, for every `N ≥ 1`, the
`N` strictly between `k^2 - k + 1` and `k^2 + k + 1` included. `Stmt_lowerBaselineHolds` shows
that the baseline holds in this form. -/
def Stmt_everyN : Prop :=
  ∀ c : Rat, lower c → ∃ g : ℕ → ℝ, IsLittleOSqrt g ∧
    ∀ N : ℕ, 1 ≤ N → ∀ b : ℝ, b < (c : ℝ) →
      ∃ G : Game, family.valid G ∧ G.numPlayers = N ∧ scaledMaxExceeds g G b

end LoopGT.AffineCongestion.Challenges.MaxCostSqrtConstant.Calibration
