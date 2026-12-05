module

public import LoopGT.Domains.PollutionShapley.Challenges.StockDependentFeedbackEquilibria

/-!
# Calibration of the challenge `stock_dependent_feedback_equilibria`

The statements that test the definitions of the challenge before it is sealed
(`docs/domain_packs.md`, "Calibration of a challenge"). Each target that
`domains/pollution_shapley/challenges/stock_dependent_feedback_equilibria.json` lists under
`calibration` names one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover
writes in `Calibration/Proof.lean`. This file holds statements only, from the challenge, the
Setup, the Core and libraries.

The targets are stated through the parts of `stmt` that the challenge names: the strategy class
`IsStrategyProfile`, the stock path `IsStockPath` of the emissions `realised` along it or of a
`deviation`, the equilibrium `IsStationaryFNE` and `DependsOnStock`. Each `distinguish` target
is a fact about these definitions that becomes false when one of them is replaced by the misread
form that its docstring names.

## The instances

All four games have `ρ = δ = γ = π = 1` and `S^0 = 0`, so `π / (γ (ρ + δ)) = 1/2` and the
constant equilibrium of [PZ03], (11), is `e_i^N = max 0 (ē_i - 1/2)`. All are valid. In
`game1` the cost of the constant emission `x` in `Γ(S, t)` is `(x - 1)^2 / 2 + S/2 + x/2`.

* `game1`: `n = 1`, `ē = 1`; `e^N = 1/2`.
* `game2`: `n = 2`, `ē = (1, 1)`; `e^N = (1/2, 1/2)`.
* `game3`: `n = 1`, `ē = 0`; the only emission is `0`.
* `game4`: `n = 2`, `ē = (0, 1)`; `e^N = (0, 1/2)`. It is outside `Game.InteriorEmissions` and
  its bounds differ.

## Misreadings without a target of their own

The misreading run listed eight misreadings. Targets rule out 1 to 5 and the first form of 7.
The others cannot be stated from the challenge's definitions:

* 6 (the characteristic function built on a stock-dependent equilibrium) and 8 (the convexity of
  that game): the challenge leaves the second part of Q10 out (its docstring, "What is left
  out"), so it defines no characteristic function, Shapley value, IDP or convexity on a
  stock-dependent equilibrium for a target to test;
* 7, the family restricted to `Game.InteriorEmissions`, to three players or to equal bounds:
  `stmt` passes the Setup's `family` to `Witness` with no further condition on the game, and a
  restricted `stmt` differs from it only through the answer to the question, which no
  calibration may assume. `Stmt_witness` shows that the class that `stmt` quantifies over has
  games outside these restrictions (`game1`, `game4`).

## Sources

* [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution cost
  reduction*, Journal of Economic Dynamics & Control 27 (2003) 381-398,
  https://doi.org/10.1016/S0165-1889(01)00053-7.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria.Calibration

open LoopGT.PollutionShapley

/-- Game 1: one player, `ρ = δ = γ = π = 1`, `ē = 1`, `S^0 = 0`. -/
abbrev game1 : Game where
  numPlayers := 1
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := fun _ => 1
  initialStock := 0

/-- Game 2: two players, `ρ = δ = γ = π = 1`, `ē = (1, 1)`, `S^0 = 0`. -/
abbrev game2 : Game where
  numPlayers := 2
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := fun _ => 1
  initialStock := 0

/-- Game 3: one player, `ρ = δ = γ = π = 1`, `ē = 0`, `S^0 = 0`. The player can emit nothing. -/
abbrev game3 : Game where
  numPlayers := 1
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := fun _ => 0
  initialStock := 0

/-- Game 4: two players, `ρ = δ = γ = π = 1`, `ē = (0, 1)`, `S^0 = 0`. Outside
`Game.InteriorEmissions`, with unequal bounds. -/
abbrev game4 : Game where
  numPlayers := 2
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := ![0, 1]
  initialStock := 0

/-- `witness`: `stmt` asks for a stock-dependent equilibrium among the feedback Nash equilibria
`IsStationaryFNE` of the valid games. That class is not empty: the constant equilibrium of
[PZ03], (11), `e_i^N = max 0 (ē_i - π / (γ (ρ + δ)))`, played as a strategy constant in the
stock, is an equilibrium of `game1`, `game2` and `game4` in the challenge's sense. This also
checks that `IsStationaryFNE` admits the constant equilibrium, as it must (the challenge asks
for equilibria "besides" it), with stock paths that exist and deviations that the others
answer. `game4` is outside `Game.InteriorEmissions`. -/
def Stmt_witness : Prop :=
  family.valid game1 ∧ IsStationaryFNE game1 (fun _ _ => 1 / 2) ∧
    family.valid game2 ∧ IsStationaryFNE game2 (fun _ _ => 1 / 2) ∧
    family.valid game4 ∧ ¬ game4.InteriorEmissions ∧
    IsStationaryFNE game4 ![fun _ => 0, fun _ => 1 / 2]

/-- The profile of `Stmt_feedbackDeviation` in `game2`: player 0 emits `0`, player 1 emits half
the stock, clipped to `[0, 1]`. -/
def feedbackProfile : Strategies game2 :=
  ![fun _ => 0, fun S => max 0 (min (S / 2) 1)]

/-- `distinguish`, against misreading 1: a deviation evaluated with the other players held at
the emission paths they take along the profile's own stock path, instead of their strategies
`φ_j(Y(τ))` reacting to the stock path `Y` of the deviation ([PZ03], Section 3, Step 2: the
strategies are functions of the state).

In `game2` with `feedbackProfile`, the profile's stock path from `(1, 0)` is
`X(τ) = e^{-τ/2}`, along which player 1 emits `e^{-τ/2}/2`. Player 0 deviates to the constant
`1/2`. Player 1 answers `φ_1(1) = 1/2`, so the total emission is `1 = δ · 1` and the stock stays
at `1`: `(fun _ => 1)` is the deviation's stock path. Misread form that makes it false: the
deviation `fun j τ => if j = 0 then 1/2 else φ_j(X(τ))`, under which the stock is
`1/2 + e^{-τ/2} - e^{-τ}/2`, whose value at `τ = 1` is not `1` (the last conjunct), so that
`(fun _ => 1)` is not its stock path. -/
def Stmt_feedbackDeviation : Prop :=
  IsStrategyProfile game2 feedbackProfile ∧
    IsStockPath game2 (realised game2 feedbackProfile fun τ => Real.exp (-(τ / 2)))
      (fun τ => Real.exp (-(τ / 2))) 1 0 ∧
    IsStockPath game2 (deviation game2 feedbackProfile 0 (fun _ => 1 / 2) fun _ => 1)
      (fun _ => 1) 1 0 ∧
    game2.stock
        (fun j τ => if j = 0 then 1 / 2 else feedbackProfile j (Real.exp (-(τ / 2)))) 1 0 1 ≠ 1

/-- `distinguish`, against misreading 2, first and second forms: "depends on the stock" read as
"is not constant as a function on `ℝ`", which counts a profile that differs from a constant only
at stocks that no path from `S ≥ 0` reaches, or only at one stock that a path leaves at once
([PZ03], Section 2: the stock is nonnegative; Section 4.2: several equilibria are several
outcomes).

In `game1`, `max 0 (min (1/2) (1/2 + S))` is a strategy of the class that equals `1/2` at every
`S ≥ 0` and `0` at `S = -1`: it does not depend on the stock in the challenge's sense, while the
misread form says it does. The strategy that emits `0` at `S = 0` and `1/2` elsewhere depends on
the stock in both senses, and the class excludes it, because it is not continuous: a strategy of
the class that differs at one stock differs on an interval, which a path from there takes a
positive time to leave. Misread form that makes it false: `DependsOnStock` as
`∃ S S', φ_i S ≠ φ_i S'` over all of `ℝ`, under which the second conjunct fails. -/
def Stmt_dependsOnStock : Prop :=
  IsStrategyProfile game1 (fun _ S => max 0 (min (1 / 2) (1 / 2 + S))) ∧
    ¬ DependsOnStock game1 (fun _ S => max 0 (min (1 / 2) (1 / 2 + S))) ∧
    (fun _ S => max 0 (min (1 / 2) (1 / 2 + S)) : Strategies game1) 0 (-1) ≠
      (fun _ S => max 0 (min (1 / 2) (1 / 2 + S)) : Strategies game1) 0 0 ∧
    DependsOnStock game1 (fun _ S => if S = 0 then 0 else 1 / 2) ∧
    ¬ IsStrategyProfile game1 (fun _ S => if S = 0 then 0 else 1 / 2)

/-- `distinguish`, against misreading 2, third form: "depends on the stock" required of every
player's strategy instead of some player's. In `game4` player 0 can emit only `0`, so under the
misread form no profile of `game4` depends on the stock. The profile in which player 0 emits `0`
and player 1 emits the stock clipped to `[0, 1]` is in the class and depends on the stock.
Misread form that makes it false: `DependsOnStock` with `∀ i` in place of `∃ i`. -/
def Stmt_somePlayer : Prop :=
  IsStrategyProfile game4 ![fun _ => 0, fun S => max 0 (min S 1)] ∧
    DependsOnStock game4 ![fun _ => 0, fun S => max 0 (min S 1)]

/-- `distinguish`, against misreading 3: the equilibrium checked only in the initial subgame
`Γ(S^0, 0)` instead of every subgame `Γ(S, t)` with `S, t ≥ 0` ([PZ03], Section 3, Step 2, and
the subgames `Γ(S, t)` of Section 3).

In `game1`, the strategy `max (1/2) (min S 1)` emits `1/2` at every stock `S ≤ 1/2`. From
`S^0 = 0` its stock path `(1 - e^{-τ})/2` stays below `1/2`, so along it the strategy emits the
constant equilibrium `1/2` of `game1`, and passes the check in `Γ(0, 0)`. From `S = 1` it emits
`1` and keeps the stock at `1`, at cost `1`, while the constant `1/2` costs `7/8` there, so it
is not an equilibrium. Misread form that makes it false: `IsStationaryFNE` with its conditions
only at `S = G.initialStock` and `t = 0`, which this strategy satisfies. -/
def Stmt_allSubgames : Prop :=
  IsStrategyProfile game1 (fun _ S => max (1 / 2) (min S 1)) ∧
    realised game1 (fun _ S => max (1 / 2) (min S 1)) (fun τ => (1 - Real.exp (-τ)) / 2) =
      game1.constEmissions (fun _ => 1 / 2) ∧
    IsStockPath game1
      (realised game1 (fun _ S => max (1 / 2) (min S 1)) fun τ => (1 - Real.exp (-τ)) / 2)
      (fun τ => (1 - Real.exp (-τ)) / 2) 0 0 ∧
    ¬ IsStationaryFNE game1 (fun _ S => max (1 / 2) (min S 1))

/-- `distinguish`, against misreading 4: the trajectory of a profile read as any solution of
`Ṡ = Σ_j φ_j(S) - δ S`, with the equilibrium condition required of every solution and no
solution required to exist, or a junk value where none exists ([PZ03], (1)).

In `game1`, the strategy that emits `1` below the stock `1/2` and `0` from `1/2` on has no stock
path from `(1/2, 0)`: the stock cannot stay at `1/2`, where the emission `0` makes it fall, nor
fall below it, where the emission `1` makes it rise. So it is not an equilibrium, through the
existence conjunct of `IsStationaryFNE`, whatever the strategy class. Misread forms that make it
false: `IsStationaryFNE` without the existence conjunct and the class, under which this
strategy, which has no stock path on `[0, ∞)` from any `S ≥ 0`, is an equilibrium vacuously;
or `IsStockPath` read as a Filippov solution, which stays at `1/2`. -/
def Stmt_pathExists : Prop :=
  (¬ ∃ X, IsStockPath game1 (realised game1 (fun _ S => if S < 1 / 2 then 1 else 0) X) X
      (1 / 2) 0) ∧
    ¬ IsStationaryFNE game1 (fun _ S => if S < 1 / 2 then 1 else 0)

/-- `distinguish`, against misreading 5: strategies with values outside the emission set
`[0, ē_i]` of [PZ03], Section 5. In `game3`, `ē = 0`, so every strategy of the class is `0` at
every stock; in `game1` the class excludes a locally Lipschitz strategy that emits `2 > ē = 1`
at stocks above `5`. Misread form that makes it false: `IsStrategyProfile` without the bounds,
which admits `φ(S) = S` in `game3` and this strategy in `game1`. -/
def Stmt_admissibleStrategies : Prop :=
  (∀ φ, IsStrategyProfile game3 φ → ∀ S, φ 0 S = 0) ∧
    ¬ IsStrategyProfile game1 (fun _ S => min 2 (max 0 (S - 4)))

/-- `distinguish`, against misreading 7, first form: a stock-dependent equilibrium in every valid
game, instead of in some ([PZ03], Sections 2 and 5: `n ≥ 1` and `ē_i ≥ 0`). `game3` is valid
and has none, since its only strategy is `0`. Misread form that makes it false: `stmt` with
`Holds family (fun _ => True)` in place of `Witness family`, which `game3` refutes. -/
def Stmt_notEveryGame : Prop :=
  family.valid game3 ∧ ¬ ∃ φ, IsStationaryFNE game3 φ ∧ DependsOnStock game3 φ

end LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria.Calibration
