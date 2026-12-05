module

public import LoopGT.Domains.PollutionShapley.Setup

/-!
# Challenge `stock_dependent_feedback_equilibria`

The question (`domains/pollution_shapley/questions.json`, Q10): for the games of the Setup, are
there feedback Nash equilibria in stationary strategies that depend on the stock, besides the
constant equilibrium of [PZ03], (11)? If there are, what are the characteristic function, the
Shapley value and its IDP built on one of them, and is the cooperative game still convex?

The challenge states the first part, a yes-or-no question, as a conjecture: a solution proves
`stmt`, the answer yes, or `¬ stmt`, the answer no. The second part is not stated (below, "What
is left out").

## Sources

* [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution cost
  reduction*, Journal of Economic Dynamics & Control 27 (2003) 381-398,
  https://doi.org/10.1016/S0165-1889(01)00053-7, the source of the sealed Setup. Section 3,
  Step 2, takes a feedback Nash equilibrium in stationary strategies as the noncooperative
  benchmark; Section 4.2 notes that Step 2 may give several equilibria and that a Shapley value
  can then be computed for each; Section 5.2 finds the equilibrium (11) among the strategies
  constant in the stock. The Setup's `Game.IsConstantFNE` is that class, and the domain's lemma
  `isConstantFNE_iff` (`Lemmas/Value.lean`) proves that in every valid game it has exactly one
  equilibrium.
* [JW20] N. Jaakkola and F. Wagener, *All symmetric equilibria in differential games with public
  goods*, Tinbergen Institute Discussion Paper TI 2020-020/II (2020),
  https://papers.tinbergen.nl/20020.pdf, Section 1: with discontinuous strategies the state
  equation may have no classical solution; the usual remedies are to rule out the profiles that
  give no well-defined solution, which makes a player's strategy set depend on the others'
  strategies, or "to ensure existence and uniqueness by imposing Lipschitz continuity on allowed
  strategies". They take a third route, Filippov solutions with adapted payoffs, in a different
  model.
* [BFFGLR25] R. Boucekkine, G. Fabbri, S. Federico, F. Gozzi, T. Loch-Temzelides and C. Ricci,
  *An integral transformation approach to differential games: a climate model application*,
  arXiv:2501.01749 (2025), Section 2.2.2: a measurable feedback map is admissible if the
  closed-loop equation has a unique solution that meets the constraints, and Definition 2.10, a
  Markov-Nash equilibrium, compares it with the admissible deviations of each player (equivalent,
  their Remark 2.11 says, to optimising over open-loop controls).

## The strategies

A stationary feedback strategy of player `i` maps the stock `S` to an emission `φ_i(S)`, the
same at every time ([PZ03], Section 3, Step 2: "stationary"). The challenge takes the strategies
that are *locally Lipschitz* in the stock, with values in the emission set `[0, ē_i]` of
[PZ03], Section 5, for every stock (`IsStrategyProfile`). This is the second remedy of [JW20]:
for every admissible open-loop path of one player, the others playing locally Lipschitz
strategies, the state equation (1) has exactly one solution from every state, because the
emissions are bounded, so the set of deviations of a player does not depend on the strategies of
the others. The class contains every constant and every affine strategy, clipped to `[0, ē_i]`.
It leaves out discontinuous strategies, for which a solution concept such as Filippov's would be
a modelling choice that the Setup does not make. The values at negative stocks are never used,
since a stock path from `S ≥ 0` stays nonnegative; any strategy on `[0, ∞)` extends to them.

The stock path that a profile generates from the state `S` at time `t` is a fixed point: the
path `X` is the Setup's `Game.stock` of the emissions realised along `X` itself
(`IsStockPath`), that is the absolutely continuous solution of (1),
`Ẋ = Σ_j e_j - δ X`, `X(t) = S`. The realised profile must be admissible (measurable, within the
bounds), so that the integral in `Game.stock` is that of (1) and not Lean's default value `0`.
Only the values of `X` on `[t, ∞)` enter the costs.

## The equilibrium

`IsStationaryFNE φ`, the feedback Nash equilibrium of [PZ03], Section 3, Step 2, in this class:
complete information, pure strategies; for every subgame `Γ(S, t)` with `S ≥ 0` and `t ≥ 0`,

* the profile `φ` generates a stock path from `(S, t)`, so that the condition below is not
  vacuous;
* for every such path `X`, every player `i`, every admissible open-loop path `d` of player `i`
  and every stock path `Y` that it generates from `(S, t)` while the others play `φ_j(Y(τ))`
  (`deviation`), the cost `W_i` of player `i` (`Game.playerCost`) is no larger along `X` than
  along `Y`.

Deviations are open-loop paths, as in `Game.IsConstantFNE`: a deviation by any strategy of
player `i` realises an admissible path along its stock path, and every admissible path is a
deviation. For a constant profile `φ_j(S) = eN_j`, `IsStationaryFNE φ` is `Game.IsConstantFNE
eN`: its stock path is `Game.stock (Game.constEmissions eN) S t`, and the deviations are the
profiles of `Game.FixesOutside {i} eN`.

## The statement

`stmt` says yes: some valid game has a feedback Nash equilibrium `φ` in this class that depends
on the stock, `φ_i(S) ≠ φ_i(S')` for some player `i` and some stocks `S, S' ≥ 0`
(`DependsOnStock`). Such a `φ` is not the constant equilibrium. Only stocks `S ≥ 0` count, so
that a constant equilibrium changed at negative stocks, which no path reaches, is not one.

`¬ stmt` says no: in every valid game, every feedback Nash equilibrium in locally Lipschitz
stationary strategies is constant on the stocks `S ≥ 0`, so it is the equilibrium of
`isConstantFNE_iff`. It does not settle the question for discontinuous strategies.

## What is left out

The second part of the question, the characteristic function, the Shapley value and the IDP built
on a stock-dependent equilibrium, and the convexity of that game, cannot be stated from the
Setup: its characteristic function `Game.charFun` fixes the players outside a coalition at
constant emissions (`Game.FixesOutside`). A characteristic function in which they play
`φ_j(S)` would be new modelling, a question of its own once the first part is answered yes.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria

open LoopGT.PollutionShapley

/-- A profile of stationary feedback strategies: `φ i S` is the emission of player `i` when the
stock is `S`, at every time. -/
abbrev Strategies (G : Game) : Type := Fin G.numPlayers → ℝ → ℝ

/-- The strategies of the challenge: every `φ_i` is locally Lipschitz in the stock and takes its
values in the emission set `[0, ē_i]` of [PZ03], Section 5. -/
def IsStrategyProfile (G : Game) (φ : Strategies G) : Prop :=
  ∀ i, LocallyLipschitz (φ i) ∧ ∀ S, 0 ≤ φ i S ∧ φ i S ≤ G.maxEmission i

/-- The emissions realised along the stock path `X` when every player `j` plays `φ_j`:
`e_j(τ) = φ_j(X(τ))`. -/
def realised (G : Game) (φ : Strategies G) (X : ℝ → ℝ) : G.Emissions :=
  fun j τ => φ j (X τ)

/-- The emissions realised along the stock path `X` when player `i` follows the open-loop path `d`
and every other player `j` plays `φ_j`. -/
def deviation (G : Game) (φ : Strategies G) (i : Fin G.numPlayers) (d : ℝ → ℝ) (X : ℝ → ℝ) :
    G.Emissions :=
  fun j τ => if j = i then d τ else φ j (X τ)

/-- `X` is the stock path from the stock `S` at time `t` under the emissions `e`, which may be
realised along `X` itself: `e` is admissible and `X(τ) = Game.stock e S t τ` for every `τ ≥ t`,
the solution of [PZ03], (1). -/
def IsStockPath (G : Game) (e : G.Emissions) (X : ℝ → ℝ) (S t : ℝ) : Prop :=
  G.Admissible e ∧ ∀ τ, t ≤ τ → X τ = G.stock e S t τ

/-- `φ` is a feedback Nash equilibrium of [PZ03], Section 3, Step 2, in locally Lipschitz
stationary strategies: in every subgame `Γ(S, t)` with `S ≥ 0` and `t ≥ 0`, `φ` generates a stock
path, and along every such path `X` no player `i` lowers its cost `W_i` by an admissible open-loop
path `d`, along any stock path `Y` that `d` generates while the others play `φ`. -/
def IsStationaryFNE (G : Game) (φ : Strategies G) : Prop :=
  IsStrategyProfile G φ ∧
    (∀ S t, 0 ≤ S → 0 ≤ t → ∃ X, IsStockPath G (realised G φ X) X S t) ∧
    ∀ i S t, 0 ≤ S → 0 ≤ t → ∀ X, IsStockPath G (realised G φ X) X S t →
      ∀ d Y, IsStockPath G (deviation G φ i d Y) Y S t →
        G.playerCost i (realised G φ X) S t ≤ G.playerCost i (deviation G φ i d Y) S t

/-- Some player's strategy takes different values at two nonnegative stocks. -/
def DependsOnStock (G : Game) (φ : Strategies G) : Prop :=
  ∃ i, ∃ S S', 0 ≤ S ∧ 0 ≤ S' ∧ φ i S ≠ φ i S'

/-- The conjecture, the answer yes to the first part of Q10: some valid game has a feedback Nash
equilibrium in locally Lipschitz stationary strategies with values in `[0, ē_i]` that depends on
the stock, so that it is not the constant equilibrium of [PZ03], (11). -/
def stmt : Prop :=
  LoopGT.Witness family (fun G => ∃ φ, IsStationaryFNE G φ ∧ DependsOnStock G φ)

end LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria
