module

public import LoopGT.Domains.PollutionShapley.Setup

/-!
# Challenge `convex_game_binding_emissions`

The question (`domains/pollution_shapley/questions.json`, Q8): for the valid games of the Setup
in which `InteriorEmissions` fails, so that the bound `e_i ≥ 0` binds in the optimum of some
coalition, is the cooperative game `Γ(S, t)`, built on the constant feedback Nash equilibrium,
convex for costs, `v(K ∪ M) + v(K ∩ M) ≤ v(K) + v(M)` for all coalitions `K` and `M`
(`Game.IsConvexGame`), in every subgame with `S ≥ 0` and `t ≥ 0`?

The question is a yes-or-no question about every such game at once, with no value to improve, so
the challenge is a conjecture: a solution proves `stmt`, the answer yes, or `¬ stmt`, the answer
no.

## Source

* [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution cost
  reduction*, Journal of Economic Dynamics & Control 27 (2003) 381-398,
  https://doi.org/10.1016/S0165-1889(01)00053-7, the source of the sealed Setup.
  * Section 5 imposes `0 ≤ e_i ≤ ē_i` on the emissions, and (6) to (15) are computed from
    first-order conditions that ignore it. The grand coalition's emission (7),
    `ē_i - n π / (γ (ρ + δ))`, is negative when `ē_i < n π / (γ (ρ + δ))`, that is when
    `InteriorEmissions` fails; the bound `e_i ≥ 0` then binds and (12) is not the value of the
    coalition.
  * Proposition 2, (18): "The cooperative game Γ(S, t), for any t, is convex; that is the
    characteristic function v(·; S, t) satisfies v(K) + v(M) ≥ v(K ∪ M) + v(K ∩ M), for all
    K ⊆ I, M ⊆ I." Its proof in the Appendix substitutes (12), so it covers only the games in which
    no bound binds. It is the sealed calibration target `Stmt_convexGame`, stated under
    `InteriorEmissions`.
  * Section 5.6, before Proposition 2: convexity implies "that the Shapley value is in the core
    (Shapley, 1972)", citing L. S. Shapley, *Cores of convex games*, International Journal of Game
    Theory 1 (1971/72) 11-26, https://doi.org/10.1007/BF01753431. That consequence is not part of
    `stmt`.

No published treatment of the games in which a bound binds is known
(`domains/pollution_shapley/frontier.md`, "Convexity of the cooperative game when an emission
bound binds").

## The statement

`stmt` is the calibration target `Stmt_convexGame` with the condition `InteriorEmissions`
replaced by its negation, built from the Setup alone. Its two parts are named, so that the
calibration can test each: the class of games, `IsBinding`, and what is asked of each game,
`IsConvexAtEquilibrium`.

* `Witness`: some valid game violates `InteriorEmissions`, so that the `Holds` part is not
  vacuous (`AGENTS.md`, rule 2). Any valid game with `ē_i = 0` for some player `i` is one.
* `Holds`: for every valid game in which `InteriorEmissions` fails,
  * a constant feedback Nash equilibrium `eN` exists (`Game.IsConstantFNE`), so that the
    convexity below is not vacuous for the game. [PZ03], Section 5.2, finds one by first-order
    conditions; the domain's lemma `isConstantFNE_iff` (`Lemmas/Value.lean`) proves for every
    valid game that it exists and is unique, `e_i^N = max(0, ē_i - π / (γ (ρ + δ)))`
    (`nashEmissions` there), so this part is known;
  * for every such `eN` and every `S ≥ 0`, `t ≥ 0`, the characteristic function built on `eN`
    (`Game.charFun`) satisfies (18) for all coalitions `K` and `M` (`Game.IsConvexGame`), the
    inequality for costs.

The Setup's `charFun` is the characteristic function of [PZ03], Section 3, Step 4, for every
valid game: the value of a coalition is the infimum of its cost over its admissible emission
paths, `0 ≤ e_i(τ) ≤ ē_i`, so the bound binds where it binds, and nothing in the Setup assumes
the closed forms (6) to (15).

`¬ stmt` says that some valid game in which `InteriorEmissions` fails has no constant feedback
Nash equilibrium, or has one on which, in some subgame with `S ≥ 0` and `t ≥ 0`, two coalitions
`K`, `M` have `v(K ∪ M) + v(K ∩ M) > v(K) + v(M)`. The `Witness` part is true, so it is not a way
to refute `stmt`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions

open LoopGT.PollutionShapley

/-- The class of games of the question: `InteriorEmissions` fails, so that
`ē_i < n π / (γ (ρ + δ))` for some player `i` and the bound `e_i ≥ 0` binds in the optimum of
some coalition. It is the negation of the Setup's `Game.InteriorEmissions` and nothing more: it
admits games of any number of players, symmetric ones, and games in which no Nash emission is
at its bound. -/
def IsBinding (G : Game) : Prop :=
  ¬ G.InteriorEmissions

/-- What the question asks of one game: it has a constant feedback Nash equilibrium `eN`, and
for every such `eN` the cooperative game `Γ(S, t)` built on `eN` is convex for costs,
`v(K ∪ M) + v(K ∩ M) ≤ v(K) + v(M)` for all coalitions `K` and `M` (`Game.IsConvexGame`), in
every subgame with `S ≥ 0` and `t ≥ 0`. -/
def IsConvexAtEquilibrium (G : Game) : Prop :=
  (∃ eN, G.IsConstantFNE eN) ∧
    ∀ eN, G.IsConstantFNE eN → ∀ S t, 0 ≤ S → 0 ≤ t → G.IsConvexGame eN S t

/-- The conjecture: [PZ03], Proposition 2, (18), holds in the games in which an emission bound
binds. Some valid game violates `InteriorEmissions` (`IsBinding`); and every valid game that
violates it has a constant feedback Nash equilibrium `eN`, and for every such `eN` the
cooperative game `Γ(S, t)` built on `eN` is convex for costs, `v(K ∪ M) + v(K ∩ M) ≤ v(K) + v(M)`
for all coalitions `K` and `M`, in every subgame with `S ≥ 0` and `t ≥ 0`
(`IsConvexAtEquilibrium`). -/
def stmt : Prop :=
  LoopGT.Witness family IsBinding ∧ LoopGT.Holds family IsBinding IsConvexAtEquilibrium

end LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions
