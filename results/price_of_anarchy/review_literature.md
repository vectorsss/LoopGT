# Literature search of the Reviewer: `price_of_anarchy`

Written after reading only `claim.md`, the claim unit
(`domains/pollution_shapley/claims/price_of_anarchy.json`,
`Claims/PriceOfAnarchy.lean`) and the sealed Setup, before `evidence.md`,
`summary.md`, `sources.json`, the proof and `domains/pollution_shapley/frontier.md`.

## The question

The ratio of the total Nash cost to the minimal total cost of the grand coalition in the
pollution game of Petrosjan and Zaccour (2003), Section 5, over all valid parameters, with and
without the condition that no emission bound binds. Under other names: price of anarchy,
efficiency loss of the noncooperative equilibrium, "gains from cooperation" as a ratio, cost of
noncooperation in a transboundary pollution / international environmental agreement game.

## What I did

Web searches (standard and extended) for:

1.  price of anarchy with Petrosjan / Petrosyan and Zaccour, pollution differential game,
    noncooperative to cooperative cost ratio;
2.  price of anarchy in emission games with linear damage and quadratic abatement cost, and the
    value `n²/(2n-1)` itself;
3.  price of anarchy in international environmental agreement / public goods games with
    quadratic cost and linear benefit;
4.  price of anarchy in transboundary pollution games;
5.  price of anarchy in public goods games with convex cost and capacity constraints;
6.  follow-ups of [PZ03] that compare Nash and cooperative outcomes ("gains from cooperation");
7.  Parilina, Sedakov and Zaccour on the price of anarchy in linear-state dynamic games (extended
    search), and their GERAD working paper;
8.  price of anarchy in linear-state differential games with binding nonnegativity constraints on
    emissions.

## What I found

*   **E. Parilina, A. Sedakov, G. Zaccour, *Price of anarchy in a linear-state stochastic dynamic
    game*, European Journal of Operational Research 258(2) (2017) 790-800,
    https://doi.org/10.1016/j.ejor.2016.09.025.** Working paper: GERAD Cahier G-2016-15 (March
    2016), *Price of anarchy in a dynamic game of environmental management*,
    https://www.gerad.ca/en/papers/G-2016-15. By the abstract (read on IDEAS, EconPapers and the
    GERAD page): a linear-state dynamic game over an event tree, the price of anarchy determined
    analytically, with lower and upper bounds, illustrated by a pollution control problem in two
    variants. This is the closest neighbour: a linear-state pollution game in the same research
    line (Zaccour is a coauthor of [PZ03]), with an analytic price of anarchy. I could not read the
    text: the publisher's copy is paywalled, the GERAD page links no PDF, and the obvious PDF paths
    return 404. What it might contain that matters: a closed form of the price of anarchy of a
    linear-damage, quadratic-cost emission game in terms of `n` (in the interior case, likely, as
    is usual in that line), from which the interior value `q_n` of the claim would be a
    specialisation; less likely, a treatment of binding emission bounds. Confidence that it does
    not contain the binding-bound worst case `n²/(2n-1)`: moderate. The abstract speaks of bounds
    "for this price", which suggests bounds in terms of parameters of an interior closed form.
*   **T. Başar, Q. Zhu, *Prices of anarchy, information, and cooperation in differential games*,
    Dynamic Games and Applications 1(1) (2011) 50-73, https://doi.org/10.1007/s13235-010-0002-3,
    arXiv:1103.2579.** Defines the price of anarchy for differential games and computes it for
    scalar linear-quadratic games, state cost quadratic and controls unconstrained. A different
    model; no baseline for a game with linear damage and bounded emissions.
*   **Petrosjan and Zaccour (2003)**, the source: closed forms of the Nash and cooperative costs
    under the interior condition (equations (6)-(11) by the claim's account; I have not reread
    the paper for this review, the claim's account agrees with my own derivation from the Setup).
    From these the interior ratio is an elementary computation.
*   Follow-ups of [PZ03] found in the search (adaptation investments, Yeung's condition for the
    coalitional solution, strongly time-consistent solutions; Gromova and Petrosyan) use its
    Shapley-value allocation; none that I saw computes a ratio of the Nash to the cooperative
    cost.
*   Public goods / IEA literature (Barrett 1994 type models with quadratic costs and linear
    benefits; Karp and Simon on coalition size; coarse correlated equilibria of the Barrett
    abatement game) compares equilibrium and optimal abatement or welfare in the interior case,
    but I found no price-of-anarchy bound over parameters, and nothing with capacity bounds on
    emissions that gives `n²/(2n-1)`.
*   General price-of-anarchy theory (smoothness, LP methods, capacitated games) did not show this
    game or this value.

## The strongest baseline I can name

*   For the interior case: the closed forms of [PZ03] (the ratio `q_n` is a corollary of them),
    and possibly Parilina, Sedakov and Zaccour (2017), unread.
*   For the binding case and the worst case over the whole family: nothing found. No source
    found states `n²/(2n-1)` or the unboundedness of the price of anarchy of this model.

## My own reduction (independent of the Researcher's evidence)

With constant (or, by pointwise optimisation, any) emissions, player `i`'s cost is
`γ/(2ρ)(e_i - ē_i)² + π S/(ρ+δ) + π Σ_j e_j/(ρ(ρ+δ))`, so the dynamic game is a static game in
which each player has a dominant strategy `e_i = max(0, ē_i - a)`, `a = π/(γ(ρ+δ))`, and the
grand coalition emits `max(0, ē_i - n a)`. In units of `γ a²/ρ`, with `x = ē_i/a`, the per-player
terms are `N(x) = m²/2 + n(x - m)`, `m = min(1, x)`, and `D(x) = M²/2 + n(x - M)`,
`M = min(n, x)`, plus a common stock term. I checked by hand:

*   `x ≤ 1`: `r_n D - N = (r_n - 1) x²/2 ≥ 0` (not `0`, as the sketch of `claim.md` says; this
    does not affect the statement);
*   `1 ≤ x ≤ n`: `2(2n-1)(r_n D - N) = (n x - (2n-1))²`;
*   `x ≥ n`: `r_n D - N` increases in `x`, from `(n-1)⁴/(2(2n-1))`;
*   interior: `q_n D - N = (n-1)²(x - n)/n`.

So `sup N/D = r_n`, attained at `x = 2 - 1/n`, and `q_n` under `x ≥ n`, attained at `x = n`.
The claimed values are right. The argument is a one-variable computation once the game is seen
to be static with dominant strategies; that bears on criterion 6 of the rubric.
