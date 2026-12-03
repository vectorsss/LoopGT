# Refutation attempt: `price_of_anarchy`

Explorer run `20261203T233031Z-explorer-claude-code-8352`. I read only `claim.md`, the domain
pack `domains/pollution_shapley/` and `Setup.lean`; not the claim's Lean files, its other
result files, `notes/` or other runs. Scripts are in
`runs/20261203T233031Z-explorer-claude-code-8352/scripts/`; Python 3.14.3, standard library
only (`fractions`, `random`, `math`). Every command below was run from that directory.

## Reading

A game is valid (`Game.Valid`): `n ≥ 1`, `ρ, δ, γ, π > 0`, `ē_i ≥ 0`, `S^0 ≥ 0`. Let
`a = π / (γ (ρ + δ))`, `r_n = n² / (2n - 1)` and `q_n = (2n² - 2n + 1) / n²`. `N(G, S, t)` is
`Σ_i F_i(S, t)` at a constant feedback Nash equilibrium `eN` (`IsConstantFNE`), and `D(G, S, t)`
is `coalitionValue univ eN S t`, the infimum of the grand coalition's cost over all admissible
(measurable, `[0, ē_i]`-valued) open-loop profiles.

1.  For every valid `G`: some `eN` with `IsConstantFNE` exists, and for every such `eN` and all
    `S ≥ 0`, `t ≥ 0`: `N ≤ r_n · D`.
2.  For every `n ≥ 1` there is a valid `n`-player `G` with `D(G, S^0, 0) > 0` and
    `N / D = r_n` at `(S^0, 0)`.
3.  For every valid `G` with `ē_i ≥ n a` for all `i`, and all `S, t ≥ 0`: `N ≤ q_n · D`. (Also
    that such games exist.)
4.  For every `n ≥ 1` there is a valid interior `n`-player `G` with `D > 0` and `N / D = q_n` at
    `(S^0, 0)`.
5.  For every `n ≥ 2`: `q_n < r_n`, and some valid `n`-player `G` has `q_n · D < N` at
    `(S^0, 0)`.
6.  For every real `b` some valid `G` has `b · D < N` at `(S^0, 0)`.

Points I settled myself:

*   "At every such `eN`" quantifies over all constant feedback Nash equilibria. I derived that
    there is exactly one: given the others' constants, player `i`'s cost is strictly convex in
    its own constant, with minimiser `clamp(ē_i - a, 0, ē_i)` whatever the others emit. So the
    reading "at some `eN`" and the reading "at every `eN`" coincide.
*   `D` does not depend on `eN`, since no player is outside `I`.
*   When `D = 0` (all `ē_i = 0` and `S = 0`), part 1 reads `0 ≤ 0` and `AnarchyAbove` is false.
    I did not treat the ratio as defined there.
*   The claim is precise enough to test. I found no second reading of any part that changes
    what is to be checked.

My own derivation, from the Setup and not from the claim's sketch: under constant emissions `c`
from stock `S`, player `i`'s cost is
`γ/(2ρ) (c_i - ē_i)² + π Σ_j c_j / (ρ (ρ + δ)) + π S / (ρ + δ)`. The Nash emission is
`max(0, ē_i - a)` and the cooperative emission is `max(0, ē_i - n a)`. In units of `γ a² / ρ`,
with `x = ē_i / a`, the per-player terms are exactly the claim's `N(x)` and `D(x)`, plus a
common stock term `n π S / (ρ + δ)`. Maximising `N(x) / D(x)` gives `1` on `[0, 1]`,
`(2n x - 2n + 1) / x²` on `[1, n]`, with its maximum `r_n` at `x = 2 - 1/n`, and on `[n, ∞)` a
ratio that decreases from `q_n` at `x = n`, since `N - D = (n - 1)² / 2` is constant there. A
ratio of sums is at most the largest ratio of its terms, and a common nonnegative stock term
only pulls it towards `1 ≤ r_n, q_n`. I found nothing in this derivation that disagrees with any
part of the claim, including the identities `r_n D - N` and `q_n D - N` that the sketch quotes.

## Instances that satisfy the hypotheses

*   Parts 1 and 2, `n = 2`: `ρ = δ = γ = 1`, `π = 2` (so `a = 1`), `ē = (3/2, 3/2)`, `S^0 = 0`.
    The Nash emissions are `(1/2, 1/2)` and each player's cost is `1/2 · 1² + 1 = 3/2`, so
    `N = 3`. The cooperative emissions are `(0, 0)` and each player's cost is
    `1/2 · (3/2)² = 9/8`, so `D = 9/4`. Then `N / D = 4/3 = r_2`.
*   Parts 3 and 4, `n = 2`: the same game with `ē = (2, 2) = n a`. Here `N = 5`, `D = 4` and
    `N / D = 5/4 = q_2`.
*   Smallest case, `n = 1`, `ē = 1`: valid and interior, with `N = D = 1/2` and ratio
    `1 = r_1 = q_1`.
*   The claim's attaining games (`ρ = δ = γ = 1`, `π = 2`, `S^0 = 0`, with `ē_i = 2 - 1/n` or
    `ē_i = n`) are valid, have `D > 0`, and attain exactly `r_n` and `q_n` for `n = 1, ..., 30`,
    in exact arithmetic (`search_ratio.py`).

## Attempts

1.  **The cost model against the raw integrals** (`python3 check_quadrature.py 0`, floating
    point, L5). The stock ODE is integrated by RK4 and the discounted cost by the trapezoid rule
    on `[0, 60]` with 60000 steps. Three games: `n = 2, 3, 3`, one with `ē_i = 0` for a player
    and `ρ = 1/2`, with `S ∈ {0, 1}`.
    *   The closed form above matches the raw integral at the Nash and cooperative profiles,
        with a largest error of `4.5e-7`.
    *   18 random piecewise-constant admissible profiles of the grand coalition all cost more
        than the constant optimum. The smallest excess was `0.947`.
    *   18 random piecewise-constant deviations of one player all failed to beat its Nash
        emission. The largest "gain" was `3.9e-7`, which is within the quadrature error.
2.  **Exact random search** (`python3 search_ratio.py 0` and `python3 search_ratio.py 1`,
    `Fraction` arithmetic). Each seed draws 40000 games with `n ∈ {1, ..., 7}`, rational
    `ρ, δ, γ, π ∈ (0, 4]` in steps of `1/12`, and stock `S` and `S + 1`, for 80000 (game, `S`)
    pairs per seed. There are four modes:
    *   `x_i` within `1/4` of `2 - 1/n`;
    *   symmetric games;
    *   heterogeneous games with some `ē_i = 0`;
    *   interior games.

    The search asserts `N ≤ r_n D` for every pair and `N ≤ q_n D` for every interior pair.
    Every 50th game is also checked against exact grids: 13 constant deviations per player
    against the Nash emission, and for `n ≤ 3` all `7^n` constant cooperative profiles against
    the optimum. About 1150 pairs per seed had `D = 0`, and for each of them `N = 0`.
    *   The worst ratios found (seed 0) were exactly `r_n` for `n = 1, 2, 3, 6`. For the other
        `n` they were just below `r_n`, for example `5440/2381 < 16/7` for `n = 4`.
    *   The worst interior ratio was exactly `q_n` for every `n` from 1 to 7.
    *   No assertion failed.
3.  **Exact one-dimensional grid** (same script). For `n = 1, ..., 8`, `N(x) / D(x)` over
    `x = j/96`, `0 < x ≤ 10 n`. The grid maximum is `r_n`, attained at `x = 2 - 1/n`, whenever
    the grid contains that point (`n = 1, 2, 3, 4, 6, 8`). Otherwise it is just below `r_n`.
4.  **Boundaries.**
    *   `n = 1`: the ratio is `1` throughout.
    *   `ē_i = 0` for some or all players, and `S = 0`: covered by the random search.
    *   `t`: the costs do not depend on it.
    *   `ē_i = a` and `ē_i = n a` exactly: on the grid of attempt 3.
    *   Parts 5 and 6 follow from the attaining games: the identity
        `n⁴ - (2n-1)(2n²-2n+1) = (n-1)⁴` and `r_n ≥ n/2` are checked exactly for `n ≤ 30`, and
        hold as polynomial identities.

The domain has no certificate checker, so I saved no certificate. There was no counterexample to
certify in any case.

## Counterexample

None found.

Every part of the claim agrees with my own derivation from the Setup and with 160000 exact
(game, `S`) checks. Parts 2 and 4 to 6 rest on explicit games, and I verified those exactly.
Parts 1 and 3 rest on two premises that I checked only in floating point (L5): that constant
profiles are optimal for the coalition against non-constant paths, and that the cost formula for
constant profiles is right. The domain's calibration (`grandCoalition`, `nashEquilibrium`)
states both premises.

HYPOTHESES: satisfied
REFUTATION: none
