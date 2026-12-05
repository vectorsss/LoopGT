# Refutation attempt: `shapley_side_payments`

Explorer run `20261205T030516Z-explorer-claude-code-9c29`. I read only
`claim.md`, the Setup (`lean/LoopGT/Domains/PollutionShapley/Setup.lean`)
and the domain pack's `findings.md`, `frontier.md` and `domain.json`. The
claim's Lean files and its other result files were not read.

## Reading

The model is a valid game (`Game.Valid`): `n ≥ 1`, `ρ, δ, γ, π > 0`, `ē_i ≥ 0`,
`S^0 ≥ 0`. There is no other hypothesis. Write `a = π/(γ(ρ+δ))` and `x_i = ē_i/a`.

I tested this reading:

*   **Existence.** A constant feedback Nash equilibrium `eN` exists. With
    the others fixed at constants, player `i`'s cost is
    `∫ e^{-ρs}(γ/2 (e_i - ē_i)² + π/(ρ+δ) Σ_j e_j) ds + πS/(ρ+δ)`. Its
    pointwise minimiser is unique: `eN_i = max(0, ē_i - a)`. So "every such
    `eN`" means this one profile.
*   **Part 1.** For all real `S`, `t`, every player `i` and every optimal
    grand-coalition profile `e`: `φ_i(S,t) = W_i(e;S,t) + τ_i`, and
    `Σ τ_i = 0`. The costs are time-invariant, so `t` plays no role. An
    optimal `e` equals the pointwise optimum `max(0, ē_i - n a)` almost
    everywhere, so `W_i` does not depend on which optimal `e` is chosen.
*   **Part 2.** For `t ≥ 0`:
    `β_i(t) = ρ φ_i(S^I(t)) - (dφ_i/dS)·Ṡ^I(t) = γ/2 (e^I_i - ē_i)² + π S^I(t) + ρ τ_i`.
    I tested it as an identity in the stock value, for `S ∈ {0, 3/2, -2}`.
*   **Part 3.** For all `i`, `j`: `ē_i ≤ ē_j ⇒ τ_j ≤ τ_i`. If also
    `ē_i < ē_j`, `ē_i < n a` and `ē_j > a`, then `τ_j < τ_i`.
*   **Part 4.** All `τ_i = 0` if and only if (all `ē_i ≤ a`) or (all
    `ē_i ≥ n a`) or (all `ē_i` are equal).
*   **Part 5.** If `n ≤ 4`, then `β_i(t) ≥ 0` for all `i` and all `t ≥ 0`.
    `S^I(t) ≥ 0` and appears with coefficient `+π`, so the worst case is
    `S^0 = 0`, `t = 0`. If `n ≥ 5`, some valid game has `β_i(0) < 0`. I also
    checked the claim's examples: `x = 7/3` gives `-2/15` for `n = 5`, and
    `x = (n-1)/2` for `n ≥ 6`.
*   **The `τ ≠ 0` example.** `n = 2`, `ρ = δ = γ = 1`, `π = 2`, `ē = (0, 2)`
    gives `τ = (3/4, -3/4)`.

I computed `φ` directly from the Setup's definitions. I did not use the
claim's closed form for `v(K)`. For each coalition `K`, the members emit the
pointwise optimum `clamp(ē_l - |K| a, 0, ē_l)` and the outsiders emit `eN`.
`v(K)` is the members' total discounted cost under that constant profile,
with the stock solved in closed form. For a singleton, `v({i})` is the Nash
cost. `φ` is then the Shapley sum over all `2^n` coalitions, and `β` is
`ρφ - φ' Ṡ`. I compared these values with the claim's `τ`, built from
`D_n` and `kink`.

## Instances that satisfy the hypotheses

Every valid game satisfies the hypotheses. Exact instances I checked:

*   The smallest: `n = 1`, `ρ = δ = 1`, `γ = 1`, `π = 2`, `ē = (0)`, `S^0 = 0`.
    Here `τ = 0` and `β_0 ≡ 0`.
*   `n = 2`, `ρ = δ = γ = 1`, `π = 2` (`a = 1`), `ē = (0, 2)`. The
    brute-force `φ - W` is `(3/4, -3/4)` at `S = 0`, the same as the claim's `τ`.
*   `n = 5`, same parameters, `ē = (7/3, 0, 0, 0, 0)`, `S^0 = 0`. The
    brute-force Shapley IDP gives `β_0(0) = -2/15`.

## Attempts

All arithmetic is exact (Python `fractions.Fraction`, Python 3.12.9). The
symbolic minimisation used sympy 1.14.0. Scripts are in
`runs/20261205T030516Z-explorer-claude-code-9c29/scripts/`.

1.  `python3 refute.py 0` (seed 0, about 2.5 min) runs three checks:
    *   **Exhaustive grid**, `n = 1..4`, `a = 1` (`ρ = δ = γ = 1`, `π = 2`),
        every `x_i ∈ {0, 1/2, ..., n + 1}`: 15,424 games. This covers every
        kink `x = k`, zeros, ties, all-equal profiles and the range above
        `n`. The script checks parts 1 and 2 at three stocks, `Σ τ = 0`,
        part 3 (weak and strict, for every ordered pair), part 4 (both
        directions) and part 5 at `S^0 = 0`. **0 failures.**
    *   **Random games**, 1,500 of them: `n = 1..7`, `ρ, δ, γ, π` random
        rationals in `[1/5, 9]`, and `ē` drawn from one of three modes:
        exactly on kinks `k a`, all equal, or random rationals in
        `[0, (n+2) a]`. Same checks. **0 failures.**
    *   **The claim's examples.** For `n = 2`, `τ = (3/4, -3/4)` agrees
        with the brute-force `φ - W`. The brute-force `β_0(0)` values are:

        | `n` | `x` | `β_0(0)` |
        |---|---|---|
        | 5 | 7/3 | -2/15 |
        | 6 | 5/2 | -5/6 |
        | 7 | 3 | -13/7 |
        | 8 | 7/2 | -203/64 |
        | 9 | 4 | -43/9 |
        | 10 | 9/2 | -267/40 |
        | 11 | 5 | -195/22 |

        Every value is negative and matches the claim's formula.
2.  `python3 part5.py` checks part 5 beyond the grid. `D_n` is piecewise
    quadratic with breakpoints at the integers. On each piece the script
    finds the exact maximum of `D_n` and the exact minimum of
    `f_n(x) = min(x,n)²/2 + (1 - 1/n) D_n(x)`. Since `D_n ≤ 0`, this is the
    infimum of `β_i(0)/(γa²)` over all `x`. Results:
    *   `max D_n = 0` for `n = 1..12`.
    *   `min f_n = 0` for `n = 1..4`: no negative IDP. For `n = 4` the
        bound is not tight in the interior: the brute force at `x = 3`
        gives `β_0(0) = 7/8`.
    *   `min f_5 = -2/15` at `x = 7/3`, which is the claim's example and is
        exactly the minimum.
    *   `min f_n < 0` for `n = 6..12`, for example `-11/12` at `x = 3` for
        `n = 6`.
3.  **Boundary cases with no computation.** For `n = 1`, `τ = 0` and the
    strict part of part 3 is vacuous (it needs `ē_i < ē_j` with only one
    player). For part 4 at `n = 1`, "all `ē_i` equal" holds trivially, which
    matches `τ = 0`.

The two scripts never call the claim's formula when computing `φ`, `W`
or `β`. They use it only as the value to compare against.

What a numerical test cannot cover: real (irrational) parameters,
non-constant optimal profiles that differ from the constant optimum on a
null set, and the IDP at `t > 0` beyond the stock-affine identity. I argued
these above (time invariance, a.e. uniqueness, `S^I ≥ 0`); I did not test them.

There is no domain checker for certificates (`domains/pollution_shapley/domain.json`
lists none), so no certificate was written.

## Counterexample

none found

HYPOTHESES: satisfied
REFUTATION: none
