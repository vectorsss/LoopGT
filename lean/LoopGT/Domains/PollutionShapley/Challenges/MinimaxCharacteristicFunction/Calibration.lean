module

public import LoopGT.Domains.PollutionShapley.Challenges.MinimaxCharacteristicFunction

/-!
# Calibration of the challenge `minimax_characteristic_function`

The statements that test the definitions of the challenge before it is sealed
(`docs/domain_packs.md`, "Calibration of a challenge"). Each target that
`domains/pollution_shapley/challenges/minimax_characteristic_function.json` lists under
`calibration` names one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover
writes in `Calibration/Proof.lean`. This file holds statements only, from the challenge, the
Setup, the Core and libraries.

## The instances

Two games with two players, `ρ = δ = γ = π = 1` and `S^0 = 0`, both valid, evaluated in the
subgame `Γ(0, 0)`. Write `a = π / (ρ + δ) = 1/2` and `k = |K|`.

* `gameA`: `ē = (2, 2)`. Every optimal emission is interior (`Game.InteriorEmissions`:
  `n π / (γ (ρ + δ)) = 1 ≤ 2`), and the Nash emissions of [PZ03], (10), are
  `eN = ē_i - π / (γ (ρ + δ)) = 3/2` (`eNA`).
* `gameB`: `ē = (0, 2)`. The constraint `e_0 ≥ 0` binds, so `gameB` is a valid game outside
  `Game.InteriorEmissions`.

The values below follow from the separation of the cost of a coalition, a consequence of the
Setup's `Game.stock` and `Game.coalitionCost` (Fubini on the stock's integral):

`coalitionCost K e S t = k a S + ∫_t^∞ e^{-ρ(τ-t)} [Σ_{i∈K} γ/2 (e_i(τ) - ē_i)^2 + k a Σ_j e_j(τ)] dτ`.

The players outside `K` enter it only through the increasing term `k a Σ_{j∉K} e_j`, so the
worst case for `K` is every outsider emitting `ē_j`, and each member of `K` then minimises
`γ/2 (x - ē_i)^2 + k a x` over `x ∈ [0, ē_i]`. In `gameA`, at `S = t = 0`:

* `{0}` (`k = 1`): the member emits `3/2` at cost `7/8`, the outsider `ē_1 = 2` adds
  `a · 2 = 1`, so `v^M({0}) = 15/8`; with the outsider at its Nash emission `3/2` instead the
  cost is `7/8 + 3/4 = 13/8`, the Nash cost `F_0(0, 0)` and the Setup's `charFun eNA {0} 0 0`;
  with the outsider at `0` it is `7/8`.
* `{0, 1}` (`k = 2`): each member emits `1` at cost `3/2`, so `v^M({0, 1}) = 3`; and
  `v^M(∅) = 0`.

## Misreadings without a target

The `distinguish` targets rule out misreadings 1 to 5 of those listed for this challenge by the
misreading run; each target's `note` names its own. Three have no target:

* 6, convexity weakened to subadditivity on disjoint coalitions, or to a single pair. The
  intended `IsConvexMinimaxGame` implies the weakened predicate, so a fact that the intended
  definition satisfies and the weakened one does not would be a game in which `minimaxCharFun`
  is not convex for costs, which is the negation of what `stmt` conjectures. The separation
  above suggests no valid game is one (the members' term `Σ_{i∈K} h_i(k)`, with `h_i` concave and
  nonincreasing in `k`, is submodular), so no true statement tells the two readings apart. The
  definition is quantified over all `K, M` as written.
* 7 and 8, the comparison of the Shapley values and of the IDPs. The challenge states only the
  first part of the question and defines no Shapley value or IDP on `minimaxCharFun` (the
  challenge's docstring, "What is left out"), so these misreadings have nothing to act on.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.Challenges.MinimaxCharacteristicFunction.Calibration

open LoopGT.PollutionShapley

/-- Game `A`: two players, `ρ = δ = γ = π = 1`, `ē = (2, 2)`, `S^0 = 0`. Its optimal emissions
are interior. -/
abbrev gameA : Game where
  numPlayers := 2
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := fun _ => 2
  initialStock := 0

/-- Game `B`: two players, `ρ = δ = γ = π = 1`, `ē = (0, 2)`, `S^0 = 0`. Player `0` can emit
nothing, so the constraint `e_0 ≥ 0` binds and the game is outside `Game.InteriorEmissions`. -/
abbrev gameB : Game where
  numPlayers := 2
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := ![0, 2]
  initialStock := 0

/-- The Nash emissions of `gameA`, `ē_i - π / (γ (ρ + δ)) = 3/2` for each player ([PZ03], (10)).
The statements below use them only through the Setup's `charFun` and `nashCost`, so they do not
rely on `eNA` being an equilibrium. -/
abbrev eNA : Fin 2 → ℝ := fun _ => 3 / 2

/-- `witness`: the conjecture quantifies over every valid game, binding emissions included. Both
instances are valid, and `gameB` is outside `Game.InteriorEmissions`, so `stmt` is not
restricted to the games where [PZ03] computes its closed forms. -/
def Stmt_witness : Prop :=
  family.valid gameA ∧ family.valid gameB ∧ ¬ gameB.InteriorEmissions

/-- `distinguish`, against the players outside `K` emitting something other than the maximisers
of the cost of `K` (their Nash emissions, as in the Setup's `charFun`; their best replies; or a
coalition minimising its own cost). All of these give `13/8` for `{0}` in `gameA`, the Setup's
`charFun eNA {0} 0 0`, while the minimum guaranteed cost is `15/8`, strictly larger. -/
def Stmt_outsidersMaximise : Prop :=
  gameA.charFun eNA {0} 0 0 < minimaxCharFun gameA {0} 0 0

/-- `distinguish`, against the infimum taken over the whole admissible profile, members and
outsiders alike: then the value would be at most the cost of `{0}` under every admissible
profile. Here the profile in which the member emits `3/2` and the outsider `0` costs `{0}` only
`7/8`, strictly below its minimum guaranteed cost `15/8`. -/
def Stmt_outsidersOppose : Prop :=
  ∃ e, gameA.Admissible e ∧ gameA.coalitionCost {0} e 0 0 < minimaxCharFun gameA {0} 0 0

/-- `distinguish`, against an outsiders' maximisation or a members' minimisation that drops
admissibility (no bound `e_j ≤ ē_j`, or no measurability), where `sSup` of an unbounded set or
the integral of a non-integrable function returns Lean's default `0`. With admissibility, the
worst case against the member emitting the constant `3/2` is finite and equal to `15/8`
(attained by the outsider emitting `ē_1 = 2`), and the minimum guaranteed cost of `{0}` is
exactly `15/8`. -/
def Stmt_worstCaseFinite : Prop :=
  worstCost gameA {0} (gameA.constEmissions eNA) 0 0 = 15 / 8 ∧
    minimaxCharFun gameA {0} 0 0 = 15 / 8

/-- `distinguish`, against copying the case split of the Setup's `charFun`, which gives a single
player its Nash cost `F_i(S, t)`: the minimum guaranteed cost of the singleton `{0}` exceeds its
Nash cost by `(n - 1) a^2 / (γ ρ) = 1/4` in `gameA` (`15/8 - 13/8`). -/
def Stmt_singletonGuaranteed : Prop :=
  minimaxCharFun gameA {0} 0 0 - gameA.nashCost eNA 0 0 0 = 1 / 4

/-- `distinguish`, against convexity in the direction of payoffs,
`v(K) + v(M) ≤ v(K ∪ M) + v(K ∩ M)`, instead of the direction for costs of [PZ03],
Proposition 2, (18). `gameA` is convex for costs in `Γ(0, 0)`, and strictly so for
`K = {0}`, `M = {1}`: `v({0, 1}) + v(∅) = 3 < 15/4 = v({0}) + v({1})`, so the inequality for
payoffs fails there. -/
def Stmt_costDirection : Prop :=
  IsConvexMinimaxGame gameA 0 0

end LoopGT.PollutionShapley.Challenges.MinimaxCharacteristicFunction.Calibration
