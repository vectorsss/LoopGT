# Price of anarchy n²/(2n-1) of the Petrosjan-Zaccour pollution game at constant equilibria

**Statement.** In every valid game of the model of Petrosjan and Zaccour (JEDC 2003, Section 5)
with `n` players, whether or not an emission bound binds, and in every subgame `Γ(S, t)`, the
total cost of the players at the feedback Nash equilibrium in strategies constant in the stock
(the class in which the source finds its equilibrium; it exists and is unique in that class) is
at most `n² / (2n - 1)` times the minimal total cost of the grand coalition. For every `n` some
game attains the bound (`ē_i = (2 - 1/n) π / (γ (ρ + δ))` for every player, zero initial stock),
so this price of anarchy is unbounded over the model. Under the interior condition of the
calibration (`ē_i ≥ n π / (γ (ρ + δ))`, no bound binds) the sharp bound is
`(2n² - 2n + 1) / n² < 2`, also attained, and for `n ≥ 2` it is strictly smaller than
`n² / (2n - 1)`. Stationary feedback equilibria that depend on the stock, if any exist (an open
challenge of this domain, `stock_dependent_feedback_equilibria`), are not covered.

**Trust level.** L1: `priceOfAnarchy` is proved in Lean against the sealed Setup.

**Audit.** `python -m loopgt audit pollution_shapley`, entry
`LoopGT.PollutionShapley.PriceOfAnarchy.priceOfAnarchy`: `proved`; axioms `propext`,
`Classical.choice`, `Quot.sound`; not vacuous.

**Review level.** `draft`: the claim unit is neither sealed nor frozen. The Setup is at level
`agent`.

**Why it matters.** The price of anarchy measures what noncooperation costs, and so what the
cooperative agreement that Petrosjan and Zaccour allocate by the Shapley value is worth. Their
closed forms, valid when no emission bound binds, give a loss below a factor `2` for any number of
players; that half is a short corollary of them. The claim shows that this picture depends on the
interior condition: once the grand coalition would like a player to emit less than zero, which
happens when the players' maximal emissions are moderate (between `π / (γ (ρ + δ))` and `n` times
that), the loss at the source's equilibrium reaches `n² / (2n - 1) ≈ n/2`, so the gain from
cooperation grows without bound in the number of players. The bound is exact for every `n`, holds
in every subgame, and names the worst games. The closest work known, Parilina, Sedakov and Zaccour
(EJOR 2017), derives a price of anarchy analytically in a discrete-time linear-state pollution
game on an event tree; its text, read in full in a later recheck (`review_recheck.md`), assumes
interior solutions throughout, so it treats no binding emission bounds, and it gives neither
`n² / (2n - 1)` nor `(2n² - 2n + 1) / n²`. Başar and Zhu (Dynamic Games and Applications 2011)
study the price of anarchy in linear-quadratic games with a quadratic state cost and unbounded
controls, a different model.

## Review record

Written by `auto-research` from the review and the record of its run. The reasons are in [review.md](review.md).

*   Round 2: `SIGNIFICANCE: INCREMENTAL`, `VERDICT: APPROVE`.
*   Review run: `20261205T022742Z-reviewer-claude-code-95ca` (backend `claude-code`, model `claude-opus-5-5`).
*   Refutation run: `20261205T022332Z-explorer-claude-code-4e61` (backend `claude-code`, model `claude-opus-5-5`): `HYPOTHESES: satisfied`, `REFUTATION: none`, in [review_refutation.md](review_refutation.md).
*   Unverified sources:
    *   E. Parilina, A. Sedakov, G. Zaccour, *Price of anarchy in a linear-state stochastic dynamic game*, European Journal of Operational Research 258(2) (2017) 790-800, https://doi.org/10.1016/j.ejor.2016.09.025.
