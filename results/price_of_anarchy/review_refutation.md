# Refutation attempt: `price_of_anarchy`

Explorer run `20261205T022332Z-explorer-claude-code-4e61`. I read only `claim.md`, the Setup
`lean/LoopGT/Domains/PollutionShapley/Setup.lean`, and `domains/pollution_shapley/`
(`domain.json`, the start of `frontier.md`). I did not read the claim's Lean files, its other
result files or other runs. Scripts and their outputs are in
`runs/20261205T022332Z-explorer-claude-code-4e61/scripts/` and `runs/.../*.out`. Tools: Python
3.12.9, sympy 1.14.0, scipy 1.15.1, numpy 2.1.3.

## Reading

A game is a `Game` with `Game.Valid`: `n ≥ 1`, `ρ, δ, γ, π > 0`, `ē_i ≥ 0`, `S^0 ≥ 0`. Let
`a = π/(γ(ρ+δ))`, `r_n = n²/(2n-1)`, `q_n = (2n²-2n+1)/n²`. Let `N(S,t) = Σ_i F_i(S,t)` be the
total cost-to-go at a constant feedback Nash equilibrium `eN` (`IsConstantFNE`). Let
`C(S,t) = coalitionValue univ eN S t`, the infimum of the grand coalition's total cost over all
admissible (measurable, `[0, ē_i]`-valued) open-loop profiles. I tested:

1.  For every valid game, (a) some `eN` with `IsConstantFNE` exists, and (b) for every such `eN`
    and all `S ≥ 0, t ≥ 0`, `N(S,t) ≤ r_n C(S,t)`.
2.  For every `n ≥ 1` some valid `n`-player game has `C(S^0,0) > 0` and `N(S^0,0) = r_n C(S^0,0)`.
    The claim names one: `ρ=δ=γ=1, π=2, ē_i = 2-1/n, S^0=0`.
3.  Under `InteriorEmissions` (`ē_i ≥ n a` for all `i`), `N(S,t) ≤ q_n C(S,t)` for all `S,t ≥ 0`.
4.  For every `n ≥ 1` some valid interior `n`-player game attains `q_n`. The claim names one:
    `ē_i = n a, S^0 = 0`.
5.  For `n ≥ 2`, `q_n < r_n`, and some valid `n`-player game has `q_n C(S^0,0) < N(S^0,0)`.
6.  For every real `b` some valid game has `b C(S^0,0) < N(S^0,0)`.

I found no second reading that matters. "Price of anarchy" is limited to the constant-in-stock
equilibria, and the claim says so outright. Stock-dependent feedback equilibria are excluded on
purpose, so I did not test them.

My own derivation from the Setup, which the scripts check independently. Take the profile
`e(τ)` from `(S, t)`. By variation of constants and Fubini,
`∫_t^∞ e^{-ρ(τ-t)} S(τ) dτ = S/(ρ+δ) + (1/(ρ+δ)) ∫_t^∞ e^{-ρ(τ-t)} Σ_j e_j(τ) dτ`.
So the costs separate pointwise in time:

*   Player `i` (others fixed) minimises `γ/2 (e-ē_i)² + (π/(ρ+δ)) e` on `[0, ē_i]`, so
    `e_i = max(0, ē_i - a)` almost everywhere, and the minimiser is unique. Part 1(a) holds,
    with uniqueness.
*   The grand coalition minimises `γ/2 (e-ē_i)² + (nπ/(ρ+δ)) e`, so `e_i = max(0, ē_i - n a)`.

With `x_i = ē_i/a` and costs in units of `γa²/ρ`, I get the claim's per-player terms
`N(x) = n x + m²/2 - n m` (`m = min(1,x)`) and `D(x) = n x + M²/2 - n M` (`M = min(n,x)`). Both
totals also carry the common term `nπS/(ρ+δ) ≥ 0`. They do not depend on `t`.

## Instances that satisfy the hypotheses

*   Part 1, smallest: `n = 1, ρ = δ = γ = 1, π = 2, ē_1 = 1, S^0 = 0`. Here `a = 1`,
    `eN_1 = 0`, the cooperative emission is `0`, and `N = C = 1/2` (in units `γa²/ρ = 1`).
    The ratio is `1 = r_1 = q_1`. The game is also interior (`ē_1 = 1 = n a`).
*   Part 2: the claim's witness for `n = 2`, `ē = (3/2, 3/2)`, `S^0 = 0`. Exactly,
    `N = 4`, `C = 9/4`, ratio `16/9 · 3/4 = 4/3 = r_2`. More generally the witness gives exactly
    `r_n` for `n = 1..12` (`exact_search.py`, assertion).
*   Part 4: `ρ=δ=γ=1, π=2, ē_i = n` gives exactly `q_n` for `n = 1..12` (same script).
*   Parts 5 and 6: the part 2 witnesses for `n ≥ 2` (ratio `r_n > q_n`, `r_n ≥ n/2`).

## Attempts

1.  Symbolic (`scripts/symbolic_check.py`, `python3 symbolic_check.py`), per player:
    *   On `x ≤ 1`, `r_n D - N = (n-1)² x² / (2(2n-1))`.
    *   On `1 ≤ x ≤ n`, `r_n D - N = (nx - 2n + 1)² / (2(2n-1))`.
    *   On `x ≥ n`, `r_n D - N = (n-1)² (2nx - n² - 2n + 1) / (2(2n-1))`, which is increasing in
        `x` and equals `(n-1)⁴/(2(2n-1))` at `x = n`.
    *   On `x ≥ n`, `q_n D - N = (n-1)² (x-n)/n`.
    *   On `[1, n]`, `N/D` is maximal at `x = 2 - 1/n`, with value `r_n`.
    *   `n⁴ - (2n-1)(2n²-2n+1) = (n-1)⁴`.

    All agree with the claim's sketch. Since `r_n, q_n ≥ 1` and the stock term is common and
    nonnegative, the total bound follows. For part 1, `C = 0` happens only when every `ē_i = 0`
    and `S = 0`; then `N = 0` too and `0 ≤ 0` holds.
2.  Exact search (`scripts/exact_search.py`, `python3 -I exact_search.py 0`, seed 0, output in
    `exact_search.out`). It works in `fractions.Fraction` from the primitive cost formula, not
    from the normalised one. It covers 194,080 instances:
    *   a grid of `n = 1..4`, `ρ, δ, γ, π ∈ {1/2, 1, 2, 3}`, `ē_i ∈ {0, 1/4, ..., 4}` (all
        asymmetric pairs for `n ≤ 2`, symmetric for `n = 3, 4`), and `S ∈ {0, 1}`;
    *   20,000 random asymmetric games with `n = 1..10`, random rational parameters, `ē_i/a` in
        `[0, 2n]` and `S` in `[0, 5]`.

    There were 0 violations of `N ≤ r_n C`, and 0 of `N ≤ q_n C` among interior instances. The
    worst ratio on the grid equals `r_n` exactly for `n = 2, 3, 4` (`4/3, 9/5, 16/7`). The worst
    interior ratio equals `q_n` (`5/4, 13/9, 25/16`). The random search stays below `r_n`.
3.  Independent optimal-control check (`scripts/control_check.py`, `python3 -I control_check.py 0`,
    seed 0, output in `control_check.out`). It is floating point, so evidence at L5 only. It does
    not use the pointwise argument: piecewise-constant emissions on 40 steps of `[0, 40]`, the
    stock integrated exactly on each step, the cost by quadrature, and L-BFGS-B from random
    starts. It ran 12 random games with `n ≤ 3`, some with emission bounds that bind and some
    with `S > 0`. Neither the grand coalition nor any player's best response to the constant
    Nash emissions found a time-varying path cheaper than the claimed constant one: the maximal
    relative gain was `0`. This supports the claim that constant emissions are optimal and
    `eN = max(0, ē - a)`.
4.  Closed-form cost of constant emissions against adaptive quadrature over `[0, ∞)`
    (`scripts/closed_form_check.py`, 200 random instances): the maximal relative error was
    `4.0e-16`.
5.  Boundary cases:
    *   `n = 1` (`r_1 = q_1 = 1`; Nash and cooperative coincide);
    *   all `ē_i = 0` (`C = N = 0` at `S = 0`; with `S > 0` the ratio is `1`);
    *   `ē_i` exactly at the kinks `a` and `n a`;
    *   large `S` (the ratio goes to `1`);
    *   mixed profiles with some `ē_i = 0`.

    None breaks the statement.

The domain declares no certificate checker, so there was nothing to run
`python -m loopgt verify` on.

Minor wording point, not a refutation: the closing sentence of the Statement says the worst game
has `ē_i < n a`. That holds for `n ≥ 2`, but for `n = 1` the witness has `ē_1 = a = n a`. Since
`r_1 = 1`, nothing depends on it.

## Counterexample

none found

HYPOTHESES: satisfied
REFUTATION: none
