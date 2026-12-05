module

public import LoopGT.Domains.PollutionShapley.Setup

/-!
# Challenge `minimax_characteristic_function`

The question (`domains/pollution_shapley/questions.json`, Q11): for the games of the Setup,
replace the characteristic function of [PZ03], in which the players outside a coalition `K` emit
their Nash emissions, by that of von Neumann and Morgenstern, in which they choose admissible
emissions that maximise the cost of `K`. Is the resulting cooperative game convex for costs, and
how do its Shapley value and its IDP compare with those of [PZ03]?

The challenge states the first part, a yes-or-no question about every valid game at once, as a
conjecture: a solution proves `stmt`, the answer yes, or `¬ stmt`, the answer no. The second part
is not stated (below, "What is left out").

## Sources

* [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution cost
  reduction*, Journal of Economic Dynamics & Control 27 (2003) 381-398,
  https://doi.org/10.1016/S0165-1889(01)00053-7, the source of the sealed Setup.
  * Section 4.2, "The characteristic function": "A first option is the one offered by Von Neumann
    and Morgenstern (1944) where they assumed that the left-out players maximize the cost of the
    considered coalition. This approach, which gives the minimum guaranteed cost, does not seem
    to be the best one in our context." The paper then takes the left-out players at their
    feedback Nash strategies (Section 3, Step 3), the Setup's `Game.charFun`.
  * Proposition 2, (18): the game built on `Game.charFun` is convex,
    `v(K) + v(M) ≥ v(K ∪ M) + v(K ∩ M)` for all `K, M ⊆ I`, the Setup's `Game.IsConvexGame`.
    Its proof substitutes the closed forms (12), so it covers the games of `InteriorEmissions`
    (the sealed calibration target `Stmt_convexGame`).
* J. von Neumann and O. Morgenstern, *Theory of Games and Economic Behavior*, Princeton
  University Press, 1944, cited here as [PZ03] cites it and only for the definition that [PZ03],
  Section 4.2, attributes to it. It was not reread for this challenge.

## The characteristic function

`minimaxCharFun K S t` is the "minimum guaranteed cost" of [PZ03], Section 4.2, of the coalition
`K` in the subgame `Γ(S, t)`:

`v(K, S, t) = inf_{e_K} sup_{e_{I \ K}} Σ_{i ∈ K} W_i(e, S, t)`,

the infimum over the admissible emission paths of the members of `K`, the supremum over the
admissible emission paths of the players outside `K`, and the cost of `K` the Setup's
`Game.coalitionCost`, the same as in `Game.coalitionValue`. Emissions are open-loop paths, as in
the Setup, and the players outside `K` choose theirs knowing the whole path of `K`, so the
supremum is the worst case that `K` must guard against: `K` is guaranteed the cost `worstCost`
of its own path, and `v` is the least such guarantee.

* The order is inf-sup, the upper value, which is the guaranteed cost of `K` that [PZ03] names.
  Here it should not matter, though nothing in the repository proves it: the cost of `K` depends
  on the emissions of the players outside `K` only through the stock, which increases with each
  of them, and the damage `π S` increases with the stock (`π > 0`). So the emission `ē_j` of
  every outsider `j` should be a dominant reply, whatever `K` emits, and the supremum attained
  there; then inf-sup and sup-inf agree, and so would a definition with feedback strategies for
  the outsiders.
* The same formula holds for every coalition. A single player `{i}` gets its own guaranteed
  cost, not its Nash cost, as von Neumann and Morgenstern define it; [PZ03] instead sets
  `v({i}) = F_i`, its Nash cost (`Game.charFun`). For the empty coalition the cost is `0`, so
  `v(∅) = 0`. For the grand coalition nobody is outside, the supremum is over `e` alone, and
  `v(I, S, t)` is the Setup's `Game.coalitionValue Finset.univ`, the same as in [PZ03].
* For a valid game the integrand of `Game.coalitionCost` is nonnegative along an admissible
  profile and bounded by a constant times `e^{-ρ(τ-t)}`, since `0 ≤ e_i ≤ ē_i` and the stock from
  `S` stays within `[0, S + Σ_j ē_j / δ]`. So the sets of costs are nonempty and bounded, and the
  supremum and the infimum are never the default value of `sSup` or `sInf` on `ℝ`.

## The statement

`stmt` is [PZ03], Proposition 2, (18), for `minimaxCharFun` in place of `Game.charFun`, in every
valid game and every subgame `Γ(S, t)` with `S ≥ 0` and `t ≥ 0`, the inequality for costs
(`IsConvexMinimaxGame`, the definition of `Game.IsConvexGame`):

* `Witness`: some valid game exists, so that the `Holds` part is not vacuous (`AGENTS.md`,
  rule 2). The domain's calibration target `Stmt_nonempty` is this fact.
* `Holds`: for every valid game, with no condition such as `InteriorEmissions`, since the question
  asks it for the games of the Setup, and every `S ≥ 0`, `t ≥ 0`, the game is convex.

`¬ stmt` says that some valid game has, in some subgame with `S ≥ 0` and `t ≥ 0`, two coalitions
`K`, `M` with `v(K ∪ M) + v(K ∩ M) > v(K) + v(M)`. The `Witness` part is true, so it is not a way
to refute `stmt`.

## What is left out

The second part of the question asks how the Shapley value and the IDP built on `minimaxCharFun`
compare with those of [PZ03]. It asks for a description, not a yes or a no, so it has no single
statement to prove or refute. The Setup's `Game.shapley` and `Game.idp` are built on
`Game.charFun`; a comparison would define their counterparts on `minimaxCharFun`, in a question
or a claim of its own.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.Challenges.MinimaxCharacteristicFunction

open LoopGT.PollutionShapley

/-- The largest cost that the players outside `K` can inflict on `K` in `Γ(S, t)` when the members
of `K` follow the paths of `e`: the supremum of `Game.coalitionCost K e'` over the admissible
profiles `e'` that agree with `e` on every member of `K`. -/
def worstCost (G : Game) (K : Finset (Fin G.numPlayers)) (e : G.Emissions) (S t : ℝ) : ℝ :=
  sSup {c | ∃ e', G.Admissible e' ∧ (∀ i ∈ K, e' i = e i) ∧ c = G.coalitionCost K e' S t}

/-- The characteristic function of von Neumann and Morgenstern, the minimum guaranteed cost of the
coalition `K` in `Γ(S, t)` ([PZ03], Section 4.2): the infimum of `worstCost K e` over the
admissible profiles `e`, of which only the paths of the members of `K` matter. -/
def minimaxCharFun (G : Game) (K : Finset (Fin G.numPlayers)) (S t : ℝ) : ℝ :=
  sInf {c | ∃ e, G.Admissible e ∧ c = worstCost G K e S t}

/-- The cooperative game `Γ(S, t)` with the characteristic function `minimaxCharFun` is convex for
costs, as in [PZ03], Proposition 2, (18): `v(K ∪ M) + v(K ∩ M) ≤ v(K) + v(M)` for all coalitions
`K, M ⊆ I`. -/
def IsConvexMinimaxGame (G : Game) (S t : ℝ) : Prop :=
  ∀ K M : Finset (Fin G.numPlayers),
    minimaxCharFun G (K ∪ M) S t + minimaxCharFun G (K ∩ M) S t ≤
      minimaxCharFun G K S t + minimaxCharFun G M S t

/-- The conjecture, the answer yes to the first part of Q11: some valid game exists, and in every
valid game the cooperative game built on the characteristic function of von Neumann and
Morgenstern is convex for costs in every subgame `Γ(S, t)` with `S ≥ 0` and `t ≥ 0`. -/
def stmt : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      ∀ S t, 0 ≤ S → 0 ≤ t → IsConvexMinimaxGame G S t)

end LoopGT.PollutionShapley.Challenges.MinimaxCharacteristicFunction
