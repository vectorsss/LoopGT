# Refutation attempt: shapley_side_payments

Run `20261207T073249Z-explorer-claude-code-dfa7`, Explorer. I read `claim.md`, the Setup
`lean/LoopGT/Domains/PollutionShapley/Setup.lean` and `domains/pollution_shapley/domain.json`,
and nothing else of the claim. Scripts are in
`runs/20261207T073249Z-explorer-claude-code-dfa7/scripts/` (Python 3.12.9, `fractions`, sympy
1.14.0). Every number below is exact rational arithmetic.

## Reading

Family: games of the Setup with `Game.Valid` (`n ≥ 1`, `ρ, δ, γ, π > 0`, `ē_i ≥ 0`,
`S^0 ≥ 0`), with no interiority assumption. `a = π/(γ(ρ+δ))`, `x_i = ē_i/a`, `D_n`, `τ_i` and
`e^I_i` as defined in `claim.md`.

How I computed the objects without the claim's formula. Player `i`'s cost under a profile
`e` is `∫ e^{-ρu} [γ/2 (e_i(u) - ē_i)² + (π/(ρ+δ)) Σ_j e_j(u)] du + π S/(ρ+δ)`, after
exchanging the order of integration in the stock term. So every coalition problem is pointwise in
`u` and strictly convex in each member's emission: the optimum of `K`, given outsiders at Nash, is
`max(0, ē_l - |K| a)` a.e., and the unique constant FNE is `max(0, ē_l - a)`. With constant
emissions `c`, player `i`'s cost is `γ/(2ρ)(c_i - ē_i)² + πS/(ρ+δ) + π Σc/(ρ(ρ+δ))`. This
reduction is analytic, not tested. The characteristic function, the Shapley value (the Setup's
weighted sum over all coalitions) and `W_i` are then computed from the raw parameters
`(ρ, δ, γ, π, ē, S)`, not from `x` or `D_n`.

Statements tested, for every valid game:

1.  For every `S` (negative values included) and every `i`: `φ_i(S, t) = W_i(e^I; S, t) + τ_i`
    and `Σ τ_i = 0`. `t` does not enter: the game is autonomous and every cost is valued at `t`.
2.  `β_i(0) = γ/2 (e^I_i - ē_i)² + π S^0 + ρ τ_i`, with `β_i = ρ φ_i - d/dt φ_i` along `S^I`. The
    slope of `φ_i` in `S` comes from the brute-force `φ_i` at `S = 0` and `S = 1`, and part 1 at
    random `S` confirms that `φ_i` is affine in `S`. I tested only `t = 0`. For `t > 0` the same
    identity holds because `φ_i` is affine in `S` and does not depend on `t`.
3.  For all `i, j`: `ē_i ≤ ē_j ⇒ τ_j ≤ τ_i`, and `ē_i < ē_j ∧ ē_i < n a ∧ ē_j > a ⇒ τ_j < τ_i`.
    I also tested the parenthetical shape of `D_n` (`n ≥ 2`): `0` on `[0,1]`, slope at most `-n/2`
    on `[1,n]`, and `-n(8n-7)/12` on `[n,∞)`.
4.  `(∀ i, τ_i = 0) ⇔ (∀ i, ē_i ≤ a) ∨ (∀ i, ē_i ≥ n a) ∨ (all ē_i equal)`, with the boundaries
    included.
5.  For `n ≤ 4`: `β_i(t) ≥ 0` for all `i` and all `t ≥ 0`. For every `n ≥ 5`: some game has
    `β_i(0) < 0`, with the stated witnesses.

There is one reduction for part 5. At `S^0 = 0`, `t = 0`, part 2 gives
`β_i(0)/(γa²) = min(x_i,n)²/2 + D_n(x_i) - mean_j D_n(x_j)`. `S^I(t) ≥ 0` only adds `π S^I(t)`,
and `D_n ≤ 0`, so the infimum over all games is
`h_n(x) = min(x,n)²/2 + (1 - 1/n) D_n(x)`, minimised over `x ≥ 0`, with the other players at
`x_j ≤ 1`. The reduction relies on the part 2 formula, which I checked by brute force for
`n ≤ 7`.

The claim is precise enough to test. I found no second reading that changes what is tested.

## Instances that satisfy the hypotheses

Every `Game.Valid` instance satisfies the hypotheses. The smallest: `n = 1`,
`ρ = δ = γ = 1`, `π = 2` (`a = 1`), `ē = (0)`, `S^0 = 0`. Instances outside
`InteriorEmissions` with `τ ≠ 0`, checked exactly:

*   `n = 2`, `ρ = δ = γ = 1`, `π = 2`, `ē = (0, 2)`: brute-force `φ - W = (3/4, -3/4) = τ`.
*   `n = 2`, `ē = (2, 3)`, same parameters: `e^I = (0, 1)`, `τ = (0, 0)` (part 4's example).
*   `n = 5`, `ē = (7/3, 0, 0, 0, 0)`, `S^0 = 0`: brute-force `β_0(0) = -2/15`.
*   `n = 6`, `ē = (3, 7/6, 7/6, 7/6, 7/6, 7/6)`, `S^0 = 0`: brute-force `β_0(0) = -215/432`, the
    value that `claim.md` reports.

## Attempts

All checks were exact, and none failed.

*   `scripts/refute.py` (`python3 refute.py 0`, then `python3 refute.py 1`). It runs a full
    brute-force Shapley value over all `2^n` coalitions and checks parts 1 to 5 on each game:
    *   Grid with `a = 1` (`ρ = δ = γ = 1`, `π = 2`), `S = 0`, `x_i ∈ {0, 1/3, 1/2, ..., 6}`
        (24 values, so the kinks at the integers and the ties are hit): all 12,719 profiles with
        `n ≤ 3`, including `n = 1`, all-zero capacities and the boundaries `x = 1` and `x = n`.
    *   `n = 4`, `x_i ∈ {0, 1/2, ..., 5}`: 1,001 sorted profiles.
    *   Random games: 400 per seed, for seeds 0 and 1, so 800 in total. `n` is uniform in
        `1..7`; `ρ, δ, γ, π` are random rationals `p/q` with `p, q ∈ 1..9`; `ē_i = a·k/6` with
        `k ∈ 0..24n`; a tie is forced with probability 0.3; `S ∈ [-5, 20]` is rational.
        These games test that `τ` scales with `γa²/ρ` and that part 1 holds for negative `S`.
    *   Result: 0 failures of parts 1, 2, 3 (weak and strict), 4 and 5 (`n ≤ 4`).
*   `scripts/part5.py` (`python3 part5.py`):
    *   Exact minimum of `h_n` with sympy, piece by piece on `[k, k+1]` and on `[n, ∞)`,
        cross-checked against the `Fraction` implementation. The minimum is `0` for
        `n = 2, 3, 4`, so part 5's `≥ 0` holds with equality at `x = 0`. It is `-2/15` at
        `x = 7/3` for `n = 5`, which is the claim's witness and the exact minimiser. It is
        `-11/12` for `n = 6`, `-113/56` for `n = 7` and `-55/16` for `n = 8`.
    *   The witness `ē = ((n-1)/2, 0, ..., 0)`, `a = 1`, `S^0 = 0`, for every `n = 6..40`. Its
        brute-force Shapley value groups coalitions by size and by whether they contain player
        `0`. `β_0(0)` is negative for every `n` and at most `(n-1)(5-n)/8`, the claim's bound;
        for example it is `-5/6` for `n = 6` and `-63739/320` for `n = 40`.
*   `scripts/dshape.py` (`python3 dshape.py`): the shape of `D_n` stated in part 3, for
    `n = 2..12` on a grid of step `1/12` over `[0, n+3]`, 1,331 points. There were 0 violations.

What this does not cover: `n ≥ 8` with arbitrary capacities, where the brute force is too
costly; `n ≥ 41` for the part 5 witnesses; irrational parameters; and the step that reduces
measurable paths to constant ones, which is an argument rather than a test.

## Counterexample

None found. The domain has no certificate checker, so there is no certificate.

HYPOTHESES: satisfied
REFUTATION: none
