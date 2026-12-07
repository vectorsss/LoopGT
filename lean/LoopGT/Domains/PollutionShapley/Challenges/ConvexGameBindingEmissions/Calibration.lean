module

public import LoopGT.Domains.PollutionShapley.Challenges.ConvexGameBindingEmissions

/-!
# Calibration of the challenge `convex_game_binding_emissions`

The statements that test the definitions of the challenge before it is sealed
(`docs/domain_packs.md`, "Calibration of a challenge"). Each target that
`domains/pollution_shapley/challenges/convex_game_binding_emissions/calibration.json` lists names
one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only, from the challenge, the Setup, the
Core and libraries.

The targets are stated through the two parts of `stmt` that the challenge names: the class of
games `IsBinding` and the property `IsConvexAtEquilibrium` that `stmt` asks of each of them, and
through the Setup's `Game.charFun` and `Game.IsConstantFNE`, on which that property is built.
Each `distinguish` target is a fact about these definitions that a misreading listed for the
challenge would not satisfy; its docstring names the misreading.

## The instances

All four games have `ρ = δ = γ = π = 1` and `S^0 = 0`, so the marginal damage of a coalition of
`k` players is `a_k = k π / (ρ + δ) = k / 2`, `InteriorEmissions` reads `n / 2 ≤ ē_i` for every
`i`, and the unique constant feedback Nash equilibrium is `e_i^N = max 0 (ē_i - 1/2)`. The
optimum of a coalition of `k` players, the others at `e^N`, is `max 0 (ē_i - k/2)` for each
member, and with constant emissions `x` the cost of `K` in `Γ(S, t)` is
`Σ_{i ∈ K} (x_i - ē_i)^2 / 2 + (|K| / 2) (Σ_j x_j + S)`. All values below are at `S = 0`,
`t = 0`; at other `S` every `v(K)` gains `|K| S / 2`.

* `symmetricGame`, `G(3/4, 3/4)`, `n = 2`: not interior (`3/4 < 1`); Nash emissions
  `(1/4, 1/4)`, none at its bound; the grand coalition emits `(0, 0)`.
  `v(∅) = 0`, `v({0}) = v({1}) = 3/8`, `v({0, 1}) = 9/16`.
* `asymmetricGame`, `G(1/4, 1)`, `n = 2`: not interior (`1/4 < 1`), while player 1 has
  `ē_1 = 1 = n/2`; Nash emissions `(0, 1/2)`. `v({0}) = 9/32`, `v({1}) = 3/8`,
  `v({0, 1}) = 17/32`.
* `threePlayerGame`, `G(1/4, 1, 2)`, `n = 3`: not interior (`1/4, 1 < 3/2`); Nash emissions
  `(0, 1/2, 3/2)`.
* `interiorGame`, `G(1, 1)`, `n = 2`: interior, `ē_i = 1 = n/2` for both players.

The values were computed with exact rationals from the formula above; the Setup gives them
through the domain's lemma `Game.charFun_eq` (`Lemmas/Value.lean`).

## The misreadings

The misreading run listed eight misreadings. Each has a target of its own:

1. the closed forms (6), (12), (13) of [PZ03], which ignore `e_i ≥ 0`: `constrainedValue`;
2. the Nash emission (11) without the cut at `0`, or `eN` left unconstrained:
   `clippedEquilibrium`;
3. the gloss "`v` no longer depends on `K` only through `|K|`" made a hypothesis:
   `symmetricBinding`;
4. the negation of `InteriorEmissions` rewritten with a wrong threshold, quantifier or weak
   inequality: `bindingThreshold`;
5. the family restricted to three players, or to `n ≥ 3`: `twoPlayers`;
6. convexity weakened to subadditivity on disjoint pairs: `overlappingPairs`;
7. the inequality in the direction for payoffs: `costDirection`;
8. some game, or some `(S, t)`, in place of every one: `everyGame`.

Targets 3, 4 and 7 are false under their misreading. Targets 1 and 2 are values of the Setup's
`charFun` and `IsConstantFNE` that the misread quantities do not have. Targets 5, 6 and 8 say what
`stmt` or `IsConvexAtEquilibrium` implies; under their misreading the implication would need the
convexity of a game proved outright, or, for 6 and 8, the answer to the question, since the
small games of this file are all convex and no target may assume the answer.

## Sources

* [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution cost
  reduction*, Journal of Economic Dynamics & Control 27 (2003) 381-398,
  https://doi.org/10.1016/S0165-1889(01)00053-7: Section 3, Steps 1 to 4 (the characteristic
  function as a minimal cost), Section 5 (`0 ≤ e_i ≤ ē_i`, (6) to (15)) and Proposition 2, (18).
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration

open LoopGT.PollutionShapley

/-- `G(3/4, 3/4)`: two players, `ρ = δ = γ = π = 1`, `ē = (3/4, 3/4)`, `S^0 = 0`. Outside
`Game.InteriorEmissions`, symmetric, and no Nash emission at its bound. -/
abbrev symmetricGame : Game where
  numPlayers := 2
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := fun _ => 3 / 4
  initialStock := 0

/-- `G(1/4, 1)`: two players, `ρ = δ = γ = π = 1`, `ē = (1/4, 1)`, `S^0 = 0`. Outside
`Game.InteriorEmissions`; player 1 is exactly at the threshold `n π / (γ (ρ + δ)) = 1`. -/
abbrev asymmetricGame : Game where
  numPlayers := 2
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := ![1 / 4, 1]
  initialStock := 0

/-- `G(1/4, 1, 2)`: three players, `ρ = δ = γ = π = 1`, `ē = (1/4, 1, 2)`, `S^0 = 0`. Outside
`Game.InteriorEmissions`. -/
abbrev threePlayerGame : Game where
  numPlayers := 3
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := ![1 / 4, 1, 2]
  initialStock := 0

/-- `G(1, 1)`: two players, `ρ = δ = γ = π = 1`, `ē = (1, 1)`, `S^0 = 0`. Inside
`Game.InteriorEmissions`, with equality `ē_i = n π / (γ (ρ + δ)) = 1`. -/
abbrev interiorGame : Game where
  numPlayers := 2
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := fun _ => 1
  initialStock := 0

/-- `witness`: the class of games that `stmt` quantifies over, the valid games with
`IsBinding`, is not empty: `symmetricGame`, `asymmetricGame` and `threePlayerGame` are in it. -/
def Stmt_witness : Prop :=
  family.valid symmetricGame ∧ IsBinding symmetricGame ∧
    family.valid asymmetricGame ∧ IsBinding asymmetricGame ∧
    family.valid threePlayerGame ∧ IsBinding threePlayerGame

/-- `distinguish`, against misreading 1: the characteristic function taken from the closed forms
(6), (12) and (13) of [PZ03], which come from first-order conditions without the bound
`e_i ≥ 0`, instead of the Setup's `charFun`, the minimal cost over admissible emissions
([PZ03], Section 3, Steps 1 and 3; Section 5, `0 ≤ e_i ≤ ē_i`). Under that reading the question
is the algebra of Proposition 2 and true for every game.

In `symmetricGame` the grand coalition emits `(0, 0)`, its bound, and
`v({0, 1}, 0, 0) = 2 · (3/4)^2 / 2 = 9/16` at every constant feedback Nash equilibrium. The
closed form (6) puts its emissions at (7), `3/4 - 1 = -1/4` each, and gives
`2 · 1^2 / 2 + (2/2) · (-1/2) = 1/2`. -/
def Stmt_constrainedValue : Prop :=
  ∀ eN, symmetricGame.IsConstantFNE eN → symmetricGame.charFun eN {0, 1} 0 0 = 9 / 16

/-- `distinguish`, against misreading 2: the equilibrium written as (11),
`e_i^N = ē_i - π / (γ (ρ + δ))`, without the cut at `0`, or `eN` left unconstrained, so that a
negative `eN j` enters `charFun` ([PZ03], Section 3, Step 2, and Section 5, `e_i ∈ [0, ē_i]`).

In `asymmetricGame` every constant feedback Nash equilibrium has `eN 0 = 0` and
`v({0}, 0, 0) = (1/4)^2 / 2 + (1/2) · (0 + 1/2) = 9/32`. Formula (11) gives `eN 0 = -1/4` and
`v({0}, 0, 0) = (1/2)^2 / 2 + (1/2) · (-1/4 + 1/2) = 1/4`. -/
def Stmt_clippedEquilibrium : Prop :=
  ∀ eN, asymmetricGame.IsConstantFNE eN →
    eN 0 = 0 ∧ asymmetricGame.charFun eN {0} 0 0 = 9 / 32

/-- `distinguish`, against misreading 3: the condition of the question restricted by the gloss
"`v(K, S, t)` no longer depends on `K` only through `|K|`", or to games with unequal bounds
`ē_i`, which leaves out the symmetric games in which a bound binds. The question's family is "the
valid games in which `InteriorEmissions` fails"; its "so that" clause describes that family and
does not restrict it.

`symmetricGame` is valid and in `IsBinding`, and at its equilibrium the two singletons have the
same value, `3/8`: its `v` depends on `K` only through `|K|`. -/
def Stmt_symmetricBinding : Prop :=
  family.valid symmetricGame ∧ IsBinding symmetricGame ∧
    ∀ eN, symmetricGame.IsConstantFNE eN →
      symmetricGame.charFun eN {0} 0 0 = 3 / 8 ∧ symmetricGame.charFun eN {1} 0 0 = 3 / 8

/-- `distinguish`, against misreading 4: the negation of `InteriorEmissions`
(`∀ i, n π / (γ (ρ + δ)) ≤ ē_i`) rewritten by hand with the wrong threshold or quantifier: the
Nash bound binds, `∃ i, ē_i < π / (γ (ρ + δ))`; every player's bound binds,
`∀ i, ē_i < n π / (γ (ρ + δ))`; or a weak inequality, `∃ i, ē_i ≤ n π / (γ (ρ + δ))`. The
negation is `∃ i, ē_i < n π / (γ (ρ + δ))`.

`symmetricGame` (`ē_i = 3/4`, no Nash bound binds, `1/2 ≤ 3/4`) and `asymmetricGame` (player 1
has `ē_1 = 1 = n π / (γ (ρ + δ))`) are in `IsBinding`; `interiorGame` (`ē_i = 1 = n/2`) is not,
although it satisfies the weak inequality. -/
def Stmt_bindingThreshold : Prop :=
  IsBinding symmetricGame ∧ IsBinding asymmetricGame ∧ ¬ IsBinding interiorGame

/-- `distinguish`, against misreading 5: the family restricted to three players, because [PZ03],
Section 5.5, fixes `n = 3` before Proposition 2, or to `n ≥ 3`. The question is about "the valid
games of the Setup", `Game.Valid`, with any `n ≥ 1`, and the Appendix of [PZ03] argues with
`|I| = n`.

`asymmetricGame` has two players, is valid and in `IsBinding`, and `stmt` asks
`IsConvexAtEquilibrium` of it. -/
def Stmt_twoPlayers : Prop :=
  asymmetricGame.numPlayers = 2 ∧ family.valid asymmetricGame ∧ IsBinding asymmetricGame ∧
    (stmt → IsConvexAtEquilibrium asymmetricGame)

/-- `distinguish`, against misreading 6: convexity weakened to subadditivity for costs,
`v(K ∪ M) ≤ v(K) + v(M)` for disjoint `K` and `M` only, which omits the pairs that overlap
([PZ03], Proposition 2, (18), "for all `K ⊆ I`, `M ⊆ I`"; the Setup's `Game.IsConvexGame`).

For every game, `IsConvexAtEquilibrium` gives the inequality of (18) for every pair of
coalitions, at every constant feedback Nash equilibrium and every `S, t ≥ 0`: for instance, in
`threePlayerGame`, the pair `K = {0, 1}`, `M = {1, 2}`, with
`v({0, 1, 2}) + v({1}) = 77/32 + 36/32 ≤ v({0, 1}) + v({1, 2}) = 65/32 + 64/32` at `S = 0`, which
no condition on disjoint pairs constrains. Under the misreading the implication would hold only
if every game that is subadditive at an equilibrium were convex there. -/
def Stmt_overlappingPairs : Prop :=
  ∀ G : Game, IsConvexAtEquilibrium G → ∀ eN, G.IsConstantFNE eN → ∀ S t, 0 ≤ S → 0 ≤ t →
    ∀ K M : Finset (Fin G.numPlayers),
      G.charFun eN (K ∪ M) S t + G.charFun eN (K ∩ M) S t ≤ G.charFun eN K S t + G.charFun eN M S t

/-- `distinguish`, against misreading 7: the inequality written in the direction for payoffs,
`v(K ∪ M) + v(K ∩ M) ≥ v(K) + v(M)`, although `v` is a cost ([PZ03], (18),
`v(K) + v(M) ≥ v(K ∪ M) + v(K ∩ M)`, "strongly subadditive").

`symmetricGame` satisfies `IsConvexAtEquilibrium`, and at its equilibrium
`v({0, 1}) + v(∅) = 9/16 < 3/4 = v({0}) + v({1})` at `S = t = 0`, so the payoff direction fails
on it. -/
def Stmt_costDirection : Prop :=
  IsConvexAtEquilibrium symmetricGame ∧
    ∀ eN, symmetricGame.IsConstantFNE eN →
      symmetricGame.charFun eN {0, 1} 0 0 + symmetricGame.charFun eN ∅ 0 0 <
        symmetricGame.charFun eN {0} 0 0 + symmetricGame.charFun eN {1} 0 0

/-- `distinguish`, against misreading 8: the question stated for some game, or for some
`(S, t)`, instead of for every valid game in which `InteriorEmissions` fails and every
`S, t ≥ 0` (`Witness` or `∃` in place of `Holds` or `∀`). A one-player game, such as `G(1/4)`,
is in `IsBinding` and convex because every two of its coalitions form a chain, so the
existential form is true for no reason.

`stmt` implies `IsConvexAtEquilibrium` for every valid game in `IsBinding`, `asymmetricGame` and
`threePlayerGame` among them; under the misreading this implication would be the open question
itself. -/
def Stmt_everyGame : Prop :=
  stmt → ∀ G : Game, family.valid G → IsBinding G → IsConvexAtEquilibrium G

end LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration
