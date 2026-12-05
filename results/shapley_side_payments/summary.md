# Side payments of the Petrosjan-Zaccour Shapley value when emission bounds bind

**Statement.** In every valid game of the model of Petrosjan and Zaccour (JEDC 2003, Section 5),
whether or not an emission bound binds, take the feedback Nash equilibrium in strategies constant
in the stock (it exists and is unique in that class, by the domain's lemma `isConstantFNE_iff`). Let `a = π / (γ (ρ + δ))`. In every subgame,
player `i`'s Shapley value is its own cost under the cooperative emissions plus a constant side
payment `τ_i = γ a²/ρ · (D_n(ē_i/a) - mean_j D_n(ē_j/a))`. The payments sum to zero. For `n ≥ 2`, `D_n` is
an explicit function that is `0` on `[0, 1]`, strictly decreasing on `[1, n]` and constant on
`[n, ∞)`; for `n = 1` the payment is `0` whatever `D_1` is. Along the cooperative stock the IDP is the player's instantaneous cooperative cost plus
the constant flow `ρ τ_i`. A player with a larger maximal emission `ē_i` never pays more. No side
payment is needed exactly when every `ē_i ≤ a`, or every `ē_i ≥ n a` (no bound binds), or all
`ē_i` are equal. With at most four players the IDP is never negative; for every `n ≥ 5` some game
has a player whose IDP is negative at the start. Stock-dependent feedback equilibria, if any exist
(the open challenge `stock_dependent_feedback_equilibria`), are not covered.

**Trust level.** L1: `shapleySidePayments` is proved in Lean against the sealed Setup.

**Audit.** `python -m loopgt audit pollution_shapley`, entry
`LoopGT.PollutionShapley.ShapleySidePayments.shapleySidePayments`: `proved`; axioms `propext`,
`Classical.choice`, `Quot.sound`.

**Review level.** `draft`: the claim unit is neither sealed nor frozen. The Setup is at level
`agent`.

**Why it matters.** Petrosjan and Zaccour present the Shapley value, paid out by a time-consistent
IDP, as the answer to "how to design transfer mechanisms" that make cooperation worth joining. In
the interior case they solve, the answer turns out to need no transfer at all: their IDP equals
each player's own cooperative cost. The claim shows that this is special. Once an emission bound
binds unevenly, the Shapley value requires a constant stream of payments. The payments always run
from the players with small maximal emissions to those with large ones, and they are given in
closed form. With five or more players they can be large enough to make an IDP flow negative, so
the scheme pays a player more than its whole instantaneous cost. The threshold `n = 5` is exact,
and the negative flow does not need players who emit nothing: in a six-player game where every
player emits at the Nash equilibrium, exact arithmetic (outside the theorem) gives an IDP of
`-215/432 γ a²` at the start. A negative flow is a net payment to the player at that instant, not a
failure of time consistency. The sealed claim `minimax_shapley_shift` already gives, in every valid
game, the gap between this Shapley value and the von Neumann-Morgenstern one. What no earlier
source or claim found gives, when a bound binds, is the closed form of the Shapley value and of its
side payments relative to each player's own cooperative cost, and the sign of its IDP. These hold
in every subgame and name the games in which no payment is needed.
They do not settle whether the Shapley value lies in the core when a bound binds; that is the
open challenge `convex_game_binding_emissions`.

## Review record

Written by `auto-research` from the review and the record of its run. The reasons are in [review.md](review.md).

*   Round 2: `SIGNIFICANCE: SUBSTANTIVE`, `VERDICT: APPROVE`.
*   Review run: `20261205T033114Z-reviewer-claude-code-2c54` (backend `claude-code`, model `claude-opus-5-5`).
*   Refutation run: `20261205T032719Z-explorer-claude-code-6d3b` (backend `claude-code`, model `claude-opus-5-5`): `HYPOTHESES: satisfied`, `REFUTATION: none`, in [review_refutation.md](review_refutation.md).
*   Unverified sources:
    *   H. Benchekroun and F. Taherkhani, "Adaptation and the Allocation of Pollution Reduction Costs", Dynamic Games and Applications 4(1) (2014) 32-57, DOI 10.1007/s13235-013-0085-8.
    *   L. A. Petrosyan and G. Zaccour, "Cooperative Differential Games with Transferable Payoffs", in Handbook of Dynamic Game Theory (2018), DOI 10.1007/978-3-319-44374-4_12.
