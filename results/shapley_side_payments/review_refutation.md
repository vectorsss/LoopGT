# Refutation attempt: shapley_side_payments

Explorer run `20261207T064138Z-explorer-claude-code-a2c7`. I read only `claim.md`, the domain
pack and the Setup (`Setup.lean`, and the `Lemmas/Value.lean` header for the form of the
coalition values). I did not read the claim's Lean files or its other result files.

## Reading

Family: the games of `Game.Valid` (`n ≥ 1`, `ρ, δ, γ, π > 0`, `ē_i ≥ 0`, `S^0 ≥ 0`), with no
interior assumption. `a = π/(γ(ρ+δ))`, `x_i = ē_i/a`, `D_n`, `τ_i` and `e^I_i = max(0, ē_i - n a)`
as defined in `claim.md`.

For every valid game:

*   (0) a constant feedback Nash equilibrium exists and is unique. I used
    `eN_i = max(0, ē_i - a)`, the pointwise best response, which does not depend on the stock.
*   (1) For every `S ∈ ℝ` (negative values included, since `Game.IsCooperativeOptimal` allows them),
    every `t`, every grand-coalition optimum `e` and every `i`: `φ_i(S, t) = W_i(e; S, t) + τ_i`,
    and `Σ_i τ_i = 0`.
*   (2) For every optimal `eI` of `Γ(S^0, 0)`, every `i` and every `t ≥ 0`:
    `β_i(t) = γ/2 (e^I_i - ē_i)² + π S^I(t) + ρ τ_i`.
*   (3) For all `i, j`: `ē_i ≤ ē_j ⇒ τ_j ≤ τ_i`. If moreover `ē_i < ē_j`, `ē_i < n a` and
    `ē_j > a`, then `τ_j < τ_i`. The shape of `D_n` stated for `n ≥ 2`: `0` on `[0, 1]`, slope
    `≤ -n/2` on `[1, n]`, and `-n(8n-7)/12` on `[n, ∞)`.
*   (4) `(∀ i, τ_i = 0) ⇔ (∀ i, ē_i ≤ a) ∨ (∀ i, ē_i ≥ n a) ∨ (all ē_i equal)`.
*   (5) If `n ≤ 4`, then `β_i(t) ≥ 0` for all `i`, all `t ≥ 0` and every optimal `eI`. For every
    `n ≥ 5`, some valid `n`-player game has `β_i(0) < 0` for some `i`.

Plus two witnesses: the `n = 2` game with `τ = (3/4, -3/4)`, and the `n = 6` example
`β_0(0) = -215/432`.

The claim has one reading. Two points of reading:

*   "Positive `τ_i`: player `i` pays" means that `φ_i` exceeds the player's own cooperative cost.
    I tested only the equations, not this gloss.
*   I took the IDP as `Game.idp` defines it, the right derivative at `t = 0`. Every characteristic
    value is affine in `S` with slope `|K| π/(ρ+δ)` and does not depend on `t`. So
    `β_i = ρ φ_i(S^I) - (π/(ρ+δ)) Ṡ^I`, with `Ṡ^I = Σ e^I - δ S^I`. An optimal `eI` that equals
    the constant optimum almost everywhere gives the same stock, so "every optimal `eI`" adds no
    case.

## Instances that satisfy the hypotheses

*   Smallest: `n = 1`, `ρ = δ = γ = π = 1`, `ē = (0)`, `S^0 = 0`. It is valid, and `τ = (0)`.
*   The claim's own witness, checked exactly: `n = 2`, `ρ = δ = γ = 1`, `π = 2` (`a = 1`),
    `ē = (0, 2)`, `S^0 = 0`. It gives `τ = (3/4, -3/4)`.
*   Part 4's example: `n = 2`, `a = 1`, `ē = (2, 3)`. It gives `τ = (0, 0)`.
*   Part 5, with `ρ = δ = γ = 1`, `π = 2` and `S^0 = 0`:
    *   `n = 5`, `ē = (7/3, 0, 0, 0, 0)` gives `β_0(0) = -2/15`.
    *   `n = 6`, `ē = (3, 7/6, 7/6, 7/6, 7/6, 7/6)` gives `β_0(0) = -215/432`.
    *   With `ē = ((n-1)/2, 0, …, 0)`, `β_0(0)` is `-5/6`, `-13/7`, `-203/64`, `-43/9`, `-267/40`,
        `-195/22` and `-363/32` for `n = 6` to `12`.

    All of these come from the brute-force Shapley value, not from the claim's formula.

So every hypothesis is satisfied, and so is each `Witness` conjunct.

## Attempts

All arithmetic is exact (`fractions.Fraction`, sympy 1.14.0, Python 3.12.9).

1.  **Brute force against the formulas**, in `runs/20261207T064138Z-explorer-claude-code-a2c7/scripts/refute.py`
    (output in `refute_out.txt`; the random seed is `20261207`). This computes the Shapley value
    from `Game.shapley`'s weights over all `2^n` coalitions. Each coalition's value comes from the
    model directly: members emit `max(0, ē_l - |K| a)`, the pointwise minimiser of the
    present-value cost, and outsiders emit `eN`. The coalition cost is
    `|K| π S/(ρ+δ) + Σ_{K} γ/(2ρ)(e_l - ē_l)² + |K| π/(ρ(ρ+δ)) Σ_j e_j`. The script then checks
    parts 1 to 4, and part 5's sign for `n ≤ 4`, on:
    *   every `ē ∈ {0, 1/2, …, 4}^n` with `a = 1`, for `n = 1, 2, 3`, and the sorted tuples for
        `n = 4`;
    *   every `ē` for `n = 2, 3` with each `x_i ∈ {k - 1/12, k, k + 1/12 : k = 0, …, 4}`, which
        puts points at the kinks and on both sides of them. The ties `x_i = 1` and `x_i = n` are
        included;
    *   3000 random games with `n = 1` to `6`. The parameters `ρ, δ, γ, π` are random rationals in
        `[1/5, 16/5]`. Each `x_i` is drawn from `[0, n + 1]` with denominators up to 7, and 20% of
        the games are symmetric. `S^0` is in `[0, 4]`.

    Part 1 was checked at `S ∈ {0, 3/2, -2, S^0}`. Part 2 was checked at `e^{-δt} ∈ {1, 1/2, 1/7, 0}`.
    The script also checks that the grand coalition's optimum is `e^I_i = max(0, ē_i - n a)`.

    Result: **7254 games, 0 failures**.
2.  **Exact minimisation for part 5**, in `scripts/idp_sign.py` (output in `idp_sign_out.txt`).
    *   The reduction. From part 2 (checked above), at `S = 0` and in units of `γ a²`,
        `β_i = min(x_i, n)²/2 + D_n(x_i) - mean D_n`. A positive `S^I` only adds to `β_i`.
        Because `D_n ≤ 0`, the infimum over the other players is at `D_n(x_j) = 0`, which gives
        `h_n(x) = min(x, n)²/2 + (1 - 1/n) D_n(x)`.
    *   The minimisation. I minimised `h_n` symbolically on each piece `[k, k+1]` and on `[n, ∞)`.
    *   Results: `min h_n = 0` for `n = 2, 3, 4`, attained at `x = 0`. For `n = 5` it is `-2/15` at
        `x = 7/3`, so the claim's witness is the exact minimiser. For `n = 6, 7, 8` it is `-11/12`,
        `-113/56` and `-55/16`.
    *   The same script confirms the stated shape of `D_n` for `n = 2` to `8`: zero, slope at most
        `-n/2`, and the constant `-n(8n-7)/12`. It also confirms `β_0(0) < 0` at `x = (n-1)/2`
        for `n = 6` to `40`, `100` and `1000`, using the formula (which the brute force checked
        for `n ≤ 12`).
3.  **Degenerate cases.**
    *   `n = 1` (random games). Part 4 holds trivially there, and part 1 holds because
        `φ = v({1})` and the Nash emission equals the cooperative one.
    *   `ē_i = 0`, `ē_i = a` and `ē_i = n a` exactly.
    *   All `ē` equal, a tie at a kink, and negative `S` in part 1.

    None fails.

No checker of the domain takes a certificate of this kind (`domain.json` names none), so I
saved no certificate.

## Counterexample

None found.

The brute-force Shapley value agrees exactly with `W_i + τ_i` in every game tested. The IDP agrees
with part 2's formula, and parts 3 and 4 hold on every grid point and random game. For `n ≤ 4`,
the exact minimum of the IDP is `0`, so it is never negative, and `n = 5` is exactly where it first
turns negative. These are samples and a piecewise minimisation that relies on parts 1 and 2 as
tested, not a proof (L5).

HYPOTHESES: satisfied
REFUTATION: none
