module

public import LoopGT.Domains.PollutionShapley.Challenges.IrrationalBehaviorProof

/-!
# Calibration of the challenge `irrational_behavior_proof`

The statements that test the definitions of the challenge before it is sealed
(`docs/domain_packs.md`, "Calibration of a challenge"). Each target that
`domains/pollution_shapley/challenges/irrational_behavior_proof.json` lists under `calibration`
names one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only, from the challenge, the Setup, the
Core and libraries.

The targets are stated through the parts of `stmt` that the challenge names: `gameClass`, the
class of games that `stmt` passes to `Witness` and `Holds`; `deviationCost`, the right side of
the condition,

  `∫_0^t e^{-ρτ} β_i(τ) dτ + e^{-ρt} F_i(S^I(t), t)`

with `β_i = Game.idp eN eI i`, `F_i = Game.nashCost eN i` and `S^I = Game.coopStock eI`; and
`ConditionAt`, the integrability of the discounted IDP on `[0, t]` together with
`deviationCost ≤ F_i(S^0, 0)`. Each `distinguish` target is a fact about one of these
definitions that becomes false when the definition is replaced by its misread form, which the
target's docstring names. The targets quantify, as `stmt` does, over every constant feedback
Nash equilibrium `eN` and every optimal cooperative profile `eI` from `S^0` at time `0`.
`Stmt_witness` says that both exist in the games used, so that those quantifiers are not
vacuous.

## The instances

All four games have `ρ = δ = γ = π = 1` and `S^0 = 0`, so `a = π / (ρ + δ) = 1/2`. All are valid.
The values follow from [PZ03], (6) to (15), for `game1` and `game2`, which satisfy
`Game.InteriorEmissions`.

* `game1`: `n = 1`, `ē = 1`. Nash and cooperative emission `1/2`; `F(S, t) = S/2 + 3/8`;
  `φ = F` (one player: `shapley = charFun {0} - charFun ∅ = nashCost`);
  `S^I(t) = (1 - e^{-t})/2`; `β(t) = S^I(t) + 1/8`. By the time consistency of the IDP
  ([PZ03], Proposition 1) the condition holds with equality for every `t ≥ 0`.
* `game2`: `n = 2`, `ē = (1, 1)`. Nash emissions `(1/2, 1/2)`, cooperative emissions `(0, 0)`,
  so `S^I(t) = 0` for every `t`, while the stock under the Nash emissions is `1 - e^{-t}`;
  `F_i(S, t) = S/2 + 5/8`, `φ_i(S, t) = S/2 + 1/2`, `β_i(t) = 1/2`. At `t = 1` the left side
  `F_i(S^0, 0)` is `5/8` and the right side `1/2 + e^{-1}/8`: the condition holds with slack
  `(1 - e^{-1})/8`.
* `game3`: `n = 1`, `ē = 0`: valid, outside `Game.InteriorEmissions` (`1/2 > 0`).
* `game4`: `n = 2`, `ē = (0, 1)`: valid, outside `Game.InteriorEmissions`
  (`n π / (γ (ρ + δ)) = 1 > 0`), with unequal bounds.

## Misreadings without a target of their own

The `distinguish` targets rule out misreadings 1 to 8 of those listed for this challenge by the
misreading run; each target's `note` names its own. Two variants named inside a misreading have
no target:

* in 3, evaluating `F_i` at time `0` instead of `t` (Yeung's `V_i(x(t), T - t)` read as a value
  at the start): the model is autonomous, so `nashCost eN i S 0 = nashCost eN i S t` in every
  valid game and the two readings are the same proposition; only the missing factor `e^{-ρt}`,
  which `Stmt_discounting` covers, changes the statement;
* `∃` in place of `∀` over `eN` or `eI`, which the misreading run lists as no misreading: the
  constant feedback Nash equilibrium is unique and all optimal cooperative profiles give the same
  stock (`Lemmas/Value.lean`, `isConstantFNE_iff`; `Lemmas/Cooperative.lean`, `coopStock_eq`).

## Sources

* [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution cost
  reduction*, Journal of Economic Dynamics & Control 27 (2003) 381-398,
  https://doi.org/10.1016/S0165-1889(01)00053-7.
* [IK10] A. V. Iljina and N. V. Kozlovskaya, *D.W.K. Yeung's condition for the coalitional
  solution of the game of pollution cost reduction*, Contributions to Game Theory and
  Management 3 (2010) 171-181, (26) and the text around it, as cited in the challenge.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.Challenges.IrrationalBehaviorProof.Calibration

open LoopGT.PollutionShapley MeasureTheory

/-- Game 1: one player, `ρ = δ = γ = π = 1`, `ē = 1`, `S^0 = 0`. Its optimal emissions are
interior. -/
abbrev game1 : Game where
  numPlayers := 1
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := fun _ => 1
  initialStock := 0

/-- Game 2: two players, `ρ = δ = γ = π = 1`, `ē = (1, 1)`, `S^0 = 0`. Its optimal emissions
are interior, and the grand coalition emits nothing. -/
abbrev game2 : Game where
  numPlayers := 2
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := fun _ => 1
  initialStock := 0

/-- Game 3: one player, `ρ = δ = γ = π = 1`, `ē = 0`, `S^0 = 0`. The player can emit nothing,
so the constraint `e_0 ≥ 0` binds and the game is outside `Game.InteriorEmissions`. -/
abbrev game3 : Game where
  numPlayers := 1
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := fun _ => 0
  initialStock := 0

/-- Game 4: two players, `ρ = δ = γ = π = 1`, `ē = (0, 1)`, `S^0 = 0`. The bounds differ, and
the game is outside `Game.InteriorEmissions`. -/
abbrev game4 : Game where
  numPlayers := 2
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := ![0, 1]
  initialStock := 0

/-- `witness`: `stmt` quantifies over the valid games of `gameClass`, binding emissions included,
and over every constant feedback Nash equilibrium and optimal cooperative profile of each.
`game1` to `game4` are valid games of `gameClass`, `game3` and `game4` are outside
`Game.InteriorEmissions`, and `game1` and `game2` have a constant feedback Nash equilibrium and an
optimal cooperative profile from `S^0` at time `0`, so the targets below that quantify over them
are not vacuous. -/
def Stmt_witness : Prop :=
  gameClass game1 ∧ family.valid game1 ∧ gameClass game2 ∧ family.valid game2 ∧
    gameClass game3 ∧ family.valid game3 ∧ ¬ game3.InteriorEmissions ∧
    gameClass game4 ∧ family.valid game4 ∧ ¬ game4.InteriorEmissions ∧
    (∃ eN, game1.IsConstantFNE eN) ∧ (∃ eI, game1.IsCooperativeOptimal eI game1.initialStock 0) ∧
    (∃ eN, game2.IsConstantFNE eN) ∧ (∃ eI, game2.IsCooperativeOptimal eI game2.initialStock 0)

/-- `distinguish`, against the inequality in Yeung's direction for payoffs, `≤` in place of the
`≥` for costs of [IK10], (26). In `game2`, at `t = 1`, `ConditionAt` holds, and the left side
`F_0(S^0, 0) = 5/8` exceeds `deviationCost = 1/2 + e^{-1}/8` by `(1 - e^{-1})/8 > 0`.
Misread form that makes it false: `ConditionAt` with `F_0(S^0, 0) ≤ deviationCost`, which fails
there. -/
def Stmt_costDirection : Prop :=
  ∀ eN, game2.IsConstantFNE eN → ∀ eI, game2.IsCooperativeOptimal eI game2.initialStock 0 →
    ConditionAt game2 eN eI 0 1 ∧
      game2.nashCost eN 0 game2.initialStock 0 - deviationCost game2 eN eI 0 1 =
        (1 - Real.exp (-1)) / 8

/-- `distinguish`, against evaluating the noncooperative cost-to-go after `t` at the stock under
the Nash emissions from `S^0` in place of the cooperative stock `S^I(t)` ([IK10], (24) and (26):
`x^N(t)` is the trajectory of the coalitional solution, here the cooperative one). In `game2`
the cooperative stock at `t = 1` is `0`, the stock under the Nash emissions is `1 - e^{-1}`,
`deviationCost` at `t = 1` is `1/2 + e^{-1}/8` and `ConditionAt` holds. Misread form that makes
it false: `deviationCost` with `F_0` at the Nash stock, whose value at `t = 1` is
`(1 - e^{-1})/2 + e^{-1} (5/8 + (1 - e^{-1})/2) = 1/2 + e^{-1} (1/8 + (1 - e^{-1})/2)`
(the integral `∫_0^1 e^{-τ}/2 dτ` is `(1 - e^{-1})/2`), which exceeds `F_0(S^0, 0)` by
`(1 - e^{-1}) (4 e^{-1} - 1)/8 > 0` (the last conjunct), so that `ConditionAt` fails. -/
def Stmt_cooperativeStock : Prop :=
  ∀ eN, game2.IsConstantFNE eN → ∀ eI, game2.IsCooperativeOptimal eI game2.initialStock 0 →
    ConditionAt game2 eN eI 0 1 ∧
      deviationCost game2 eN eI 0 1 = 1 / 2 + Real.exp (-1) / 8 ∧
      game2.coopStock eI 1 = 0 ∧
      game2.stock (game2.constEmissions eN) game2.initialStock 0 1 = 1 - Real.exp (-1) ∧
      game2.nashCost eN 0 game2.initialStock 0 <
        (∫ τ in (0 : ℝ)..1, Real.exp (-(game2.discountRate * τ)) * game2.idp eN eI 0 τ) +
          Real.exp (-(game2.discountRate * 1)) *
            game2.nashCost eN 0 (game2.stock (game2.constEmissions eN) game2.initialStock 0 1) 1

/-- `distinguish`, against misplaced discounting: `F_i(S^I(t), t)` without the factor `e^{-ρt}`
(reading `nashCost` as a value at time `0`), or the integral of `β_i` without `e^{-ρτ}`
([IK10], (26), and `Game.nashCost`, valued at time `t`). In `game1` at `t = 1`, `ConditionAt`
holds and `deviationCost` equals `F_0(S^0, 0)`. Misread forms that make it false:
`deviationCost` without `e^{-ρt}`, which raises it by `(1 - e^{-1}) F(S^I(1), 1) > 0`, or
without `e^{-ρτ}` in the integral, which raises it by `∫_0^1 (1 - e^{-τ}) β(τ) dτ > 0`; either
way `deviationCost` exceeds `F_0(S^0, 0)` (the last two conjuncts) and `ConditionAt` fails. -/
def Stmt_discounting : Prop :=
  ∀ eN, game1.IsConstantFNE eN → ∀ eI, game1.IsCooperativeOptimal eI game1.initialStock 0 →
    ConditionAt game1 eN eI 0 1 ∧
      deviationCost game1 eN eI 0 1 = game1.nashCost eN 0 game1.initialStock 0 ∧
      game1.nashCost eN 0 game1.initialStock 0 <
        (∫ τ in (0 : ℝ)..1, Real.exp (-(game1.discountRate * τ)) * game1.idp eN eI 0 τ) +
          game1.nashCost eN 0 (game1.coopStock eI 1) 1 ∧
      game1.nashCost eN 0 game1.initialStock 0 <
        (∫ τ in (0 : ℝ)..1, game1.idp eN eI 0 τ) +
          Real.exp (-(game1.discountRate * 1)) * game1.nashCost eN 0 (game1.coopStock eI 1) 1

/-- `distinguish`, against a strict inequality in place of the weak one. At `t = 0`,
`deviationCost` equals `F_i(S^0, 0)` in every game, for every `eN`, `eI` and `i` (`∫_0^0 = 0`,
`e^0 = 1`, `S^I(0) = S^0`), so `ConditionAt` holds there; and in `game1`, `ConditionAt` holds,
with equality, for every `t ≥ 0`. Misread form that makes it false: `ConditionAt` with
`deviationCost < F_i(S^0, 0)`, which fails at `t = 0` in every game. -/
def Stmt_weakInequality : Prop :=
  (∀ (G : Game) (eN : Fin G.numPlayers → ℝ) (eI : G.Emissions) (i : Fin G.numPlayers),
    ConditionAt G eN eI i 0 ∧ deviationCost G eN eI i 0 = G.nashCost eN i G.initialStock 0) ∧
    ∀ eN, game1.IsConstantFNE eN → ∀ eI, game1.IsCooperativeOptimal eI game1.initialStock 0 →
      ∀ t, 0 ≤ t →
        ConditionAt game1 eN eI 0 t ∧
          deviationCost game1 eN eI 0 t = game1.nashCost eN 0 game1.initialStock 0

/-- `distinguish`, against narrowing the family: assuming `Game.InteriorEmissions` (the case that
[IK10] proves), fixing `n = 3` as [PZ03], Section 5.5, or `n = 2`, or equal bounds `ē_i`.
`gameClass`, the class that `stmt` passes to `Witness` and `Holds`, contains `game1`, with one
player, `game2`, with two, and `game3` and `game4`, valid games outside
`Game.InteriorEmissions`, `game4` with unequal bounds. Misread forms that make it false:
`gameClass` as `Game.InteriorEmissions` (fails at `game3`), `n = 3` or `n = 2` (fails at
`game1`), or equal bounds (fails at `game4`). -/
def Stmt_wholeFamily : Prop :=
  gameClass game1 ∧ gameClass game2 ∧ gameClass game3 ∧ gameClass game4 ∧
    game1.numPlayers = 1 ∧ game2.numPlayers = 2 ∧
    family.valid game3 ∧ ¬ game3.InteriorEmissions ∧
    family.valid game4 ∧ ¬ game4.InteriorEmissions ∧ game4.maxEmission 0 ≠ game4.maxEmission 1

/-- `distinguish`, against the Shapley value `φ_i` (`Game.shapley`) in place of the Nash
cost-to-go `F_i` (`Game.nashCost`) on one side ([IK10], the sentence after (26): `V_i` is the
cost of player `i` playing alone, `V({i}, x, t)` of (21)). In `game2` at `t = 1`, `ConditionAt`
holds, `F_0(S^0, 0) - deviationCost = (1 - e^{-1})/8`, and at the cooperative stock
`F_0 = 5/8` while `φ_0 = 1/2`. Misread forms that make it false: `ConditionAt` with
`φ_0(S^0, 0) = 1/2` on the left, which is below `deviationCost = 1/2 + e^{-1}/8` (the last
conjunct), so that it fails; or `deviationCost` with `φ_0` in place of `F_0`, whose slack is
`1/8`, not `(1 - e^{-1})/8`. -/
def Stmt_nashNotShapley : Prop :=
  ∀ eN, game2.IsConstantFNE eN → ∀ eI, game2.IsCooperativeOptimal eI game2.initialStock 0 →
    ConditionAt game2 eN eI 0 1 ∧
      game2.nashCost eN 0 game2.initialStock 0 - deviationCost game2 eN eI 0 1 =
        (1 - Real.exp (-1)) / 8 ∧
      game2.nashCost eN 0 (game2.coopStock eI 1) 1 = 5 / 8 ∧
      game2.shapley eN 0 (game2.coopStock eI 1) 1 = 1 / 2 ∧
      game2.shapley eN 0 game2.initialStock 0 < deviationCost game2 eN eI 0 1

/-- An IDP of `game1` other than the IDP (4): `β'(τ) = β(τ) + 2 e^{-τ} - 1`, with `β = idp`.
Its discounted perturbation `2 e^{-2τ} - e^{-τ}` integrates to `0` over `(0, ∞)`, so `β'` is
still an IDP of [PZ03], Definition 1, and to `e^{-1} - e^{-2} > 0` over `[0, 1]`. -/
abbrev perturbedIDP (eN : Fin game1.numPlayers → ℝ) (eI : game1.Emissions) :
    Fin game1.numPlayers → ℝ → ℝ :=
  fun i τ => game1.idp eN eI i τ + 2 * Real.exp (-τ) - 1

/-- `distinguish`, against `β_i` ranging over every IDP of [PZ03], Definition 1 (`Game.IsIDP`),
in place of the IDP (4) (`Game.idp`) of [IK10], (25) and Theorem 1. In `game1` at `t = 1`,
`ConditionAt` holds with `deviationCost = F_0(S^0, 0)`. Misread form that makes it false:
`ConditionAt` for every IDP in place of `idp`, which fails for `perturbedIDP`: it is an IDP, and
with it the right side at `t = 1` exceeds `F_0(S^0, 0)` by `e^{-1} - e^{-2} > 0` (the last two
conjuncts). -/
def Stmt_theIDP : Prop :=
  ∀ eN, game1.IsConstantFNE eN → ∀ eI, game1.IsCooperativeOptimal eI game1.initialStock 0 →
    ConditionAt game1 eN eI 0 1 ∧
      deviationCost game1 eN eI 0 1 = game1.nashCost eN 0 game1.initialStock 0 ∧
      game1.IsIDP eN (perturbedIDP eN eI) ∧
      (∫ τ in (0 : ℝ)..1, Real.exp (-(game1.discountRate * τ)) * perturbedIDP eN eI 0 τ) +
          Real.exp (-(game1.discountRate * 1)) * game1.nashCost eN 0 (game1.coopStock eI 1) 1 -
        game1.nashCost eN 0 game1.initialStock 0 =
      Real.exp (-1) - Real.exp (-2)

/-- `distinguish`, against `F_i` read as the maximal guaranteed cost of player `i` playing alone
(a max-min value against the others' worst admissible emissions) in place of the cost at the
Nash equilibrium ([IK10], the sentence after (26), against (21) and (16), which compute it as
the Nash value). In `game2` at `t = 1`, `ConditionAt` holds and
`F_0(S^0, 0) - deviationCost = (1 - e^{-1})/8`, with `F_0(S^0, 0) = 5/8`. From `S^0 = 0`, when
player `1` emits `ē_1 = 1` at all times, no admissible emission of player `0` costs it less than
`7/8`, attained by emitting `1/2`, so its guaranteed cost `g` is at least `7/8`. Misread form
that makes it false: `F_0` read as `g` on both sides; since `S^I(1) = 0 = S^0` in `game2` and
the model is autonomous, the slack becomes `(1 - e^{-1}) (g - 1/2) ≥ 3 (1 - e^{-1})/8`, not
`(1 - e^{-1})/8`. -/
def Stmt_nashNotGuaranteed : Prop :=
  ∀ eN, game2.IsConstantFNE eN → ∀ eI, game2.IsCooperativeOptimal eI game2.initialStock 0 →
    ConditionAt game2 eN eI 0 1 ∧
      game2.nashCost eN 0 game2.initialStock 0 - deviationCost game2 eN eI 0 1 =
        (1 - Real.exp (-1)) / 8 ∧
      game2.nashCost eN 0 game2.initialStock 0 = 5 / 8 ∧
      game2.FixesOutside {0} game2.maxEmission (game2.constEmissions ![1 / 2, 1]) ∧
      game2.playerCost 0 (game2.constEmissions ![1 / 2, 1]) game2.initialStock 0 = 7 / 8 ∧
      ∀ e, game2.FixesOutside {0} game2.maxEmission e →
        7 / 8 ≤ game2.playerCost 0 e game2.initialStock 0

end LoopGT.PollutionShapley.Challenges.IrrationalBehaviorProof.Calibration
