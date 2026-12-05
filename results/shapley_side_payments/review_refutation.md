# Refutation attempt: shapley_side_payments

Explorer run `20261205T032719Z-explorer-claude-code-6d3b`. I read only `claim.md`, the Setup
(`lean/LoopGT/Domains/PollutionShapley/Setup.lean`, `Statements.lean`) and
`domains/pollution_shapley/findings.md`. I did not read the claim's Lean files or any other file
of the result. Scripts are in `runs/20261205T032719Z-explorer-claude-code-6d3b/scripts/`, run
from that directory with Python 3.12.9 and sympy 1.14.0. All arithmetic is exact
(`fractions.Fraction`, sympy rationals).

## Reading

The model is the Setup's `Game.Valid` with any `n ≥ 1`: `ρ, δ, γ, π > 0`, `ē_i ≥ 0`, `S^0 ≥ 0`.
There is no interiority assumption. `a = π/(γ(ρ+δ))`, `x_i = ē_i/a`, and `D_n`, `τ_i`, `e^I_i`
are as defined in `claim.md`.

Independent model (`scripts/model.py`). I built it from the Setup, not from the claim's sketch.
By Fubini, `∫_t^∞ e^{-ρ(τ-t)} S(τ) dτ = S/(ρ+δ) + ∫_t^∞ e^{-ρ(u-t)} E(u) du/(ρ+δ)`, so a
coalition's cost separates pointwise in time. Each member minimises
`γ/2 (e-ē_i)² + |K| γ a e` on `[0, ē_i]`. That gives the constant `max(0, ē_i - |K| a)`, which is
optimal almost everywhere and unique there. For `|K| = 1` this is the unique constant FNE
`max(0, ē_i - a)`. So `v(K, S, t)` is the cost of that constant profile, computed in closed form.
The script computes the Shapley value by brute force over all `2^n` coalitions with the Setup's
weights. `φ` is affine in `S` with a slope common to all players, and `S^I` solves
`Ṡ = E^I - δS`, so `β_i = ρ φ_i(S^I) - B (E^I - δ S^I)`, where `B` is the slope.

The conclusions I tested, for every valid game:

1.  For all `S` and `t` (I also tested `S < 0`) and every `i`: `φ_i(S,t) = W_i + τ_i`, where
    `W_i` is player `i`'s own cost under the grand-coalition optimum, and `Σ τ_i = 0`.
2.  For every `t ≥ 0`: `β_i(t) = γ/2 (e^I_i - ē_i)² + π S^I(t) + ρ τ_i`.
3.  `ē_i ≤ ē_j ⇒ τ_j ≤ τ_i`. Strictly, `τ_j < τ_i` if also `ē_i < ē_j`, `ē_i < n a` and
    `ē_j > a`. I also tested the parenthetical facts about the shape of `D_n` for `n ≥ 2`:
    `D_n = 0` on `[0,1]`, slope `≤ -n/2` on `[1,n]`, and `D_n = -n(8n-7)/12` on `[n,∞)`.
4.  All `τ_i = 0` ⇔ (all `ē_i ≤ a`) ∨ (all `ē_i ≥ n a`) ∨ (all `ē_i` equal).
5.  For `n ≤ 4`: `β_i(t) ≥ 0` for all `i` and all `t ≥ 0`. For every `n ≥ 5`, some valid game has
    `β_i(0) < 0`. I also checked the stated witnesses and the extra `n = 6` example.

"Every optimal profile" in parts 1 and 2 is harmless: the pointwise strict convexity makes every
optimal profile equal to the constant one almost everywhere on `(t, ∞)`, and `W_i` and `S^I`
depend only on that. The claim reads unambiguously. I found no second reading to test.

## Instances that satisfy the hypotheses

Every valid game satisfies the hypotheses, since there are no others. The smallest instance with
a nonzero transfer is `n = 2`, `ρ = δ = γ = 1`, `π = 2` (`a = 1`), `S^0 = 0`, `ē = (0, 2)`. Its
brute-force Shapley value at `S = 0` is `(3/4, 5/4)` and `τ = (3/4, -3/4)`, as stated
(`python3 part5.py`, first line).

## Attempts

*   `python3 test_claim.py` (seed 20261205) and `python3 test_claim.py 7`: 2210 random games each,
    with `n = 1..7` (200, 600, 600, 500, 200, 80, 30 games), rational `ρ, δ, γ, π ∈ [1,3]`,
    `S^0 ∈ [0,3]`, and `x_i` on a 1/6 grid in `[0, n+2]`. 20% of the games have boundary values
    `x ∈ {0, 1/2, 1, n, n+1}` and 10% have forced ties. 1632 and 1602 of them have `τ ≠ 0`.
    Each game is checked for part 1 at `S ∈ {0, 3/2, -2}`, part 2 at `S^I ∈ {S^0, 0, 5/3}`,
    part 3 on all ordered pairs, part 4, and part 5 (`β ≥ 0`) for `n ≤ 4`. There were 0 failures
    in every part.
*   `python3 grid_claim.py`: 1339 sorted profiles. For `n = 1, 2, 3`, `x` ranges over a 1/2 grid
    on `[0, n+2]`; for `n = 4`, over `[0, 5]`. The parameters are `ρ = 1/2`, `δ = 3/2`, `γ = 2`,
    `π = 5/3`, `S^0 = 1/3`. There were 0 failures.
*   `python3 part5.py`:
    *   Shape of `D_n` for `n = 2..8`, exact: `D_n` is zero on a 1/20 grid of `[0,1]` and constant
        at `-n(8n-7)/12` on 30 points of `[n, n+30/7]`. The largest chord slope on 60 subintervals
        of `[1,n]` is `-(60n+1)/120 ≤ -n/2`.
    *   Part 5 as an exact optimisation. At `t = 0` with `S^0 = 0`,
        `β_i/(γa²) = min(x_i,n)²/2 + D_n(x_i) - mean D_n`. Since `D_n ≤ 0`, the infimum over the
        other players is reached with them in `[0,1]`. It equals
        `h(x) = min(x,n)²/2 + (1-1/n) D_n(x)`, and `π S^I(t) ≥ 0` only adds to it. Minimising
        `h` piecewise in sympy gives `min h = 0` for `n = 2, 3, 4`. For `n = 4` it is also
        attained at `x = 3`, so the claim is tight there. For larger `n` the minimum is negative:
        `-2/15` at `x = 7/3` for `n = 5`, `-11/12` at `x = 3` for `n = 6`, `-113/56` for `n = 7`
        and `-55/16` for `n = 8`.
    *   Exhaustive grids of `β_i(0)` over whole profiles, computed with part 2's formula, which
        was checked above against brute force. `n = 2`: 5329 profiles on a 1/24 grid of `[0,3]`.
        `n = 3`: 117649 profiles on a 1/12 grid of `[0,4]`. `n = 4`: 194481 profiles on a 1/4
        grid of `[0,5]`. The minimum is `0` in each case, with no negative value.
    *   Witnesses, computed by brute-force Shapley value and IDP:
        *   `n = 5`, `x = (7/3, 0, 0, 0, 0)`: `β_0(0) = -2/15`.
        *   `x = ((n-1)/2, 0, …)`: `β_0(0) = -5/6, -13/7, -203/64, -43/9, -267/40` for
            `n = 6..10`.
        *   `n = 6`, `x = (3, 7/6, …, 7/6)`: `β_0(0) = -215/432`.

        All three match the claim.
*   `python3 witness_large_n.py`: with part 2's formula, `β_0(0) < 0` and `≤ (n-1)(5-n)/8` at
    `x = ((n-1)/2, 0, …)` for every `n = 6..40`. The same profile also gives `-1/10` for `n = 5`,
    which is why the claim uses `x = 7/3` there.

The domain has no certificate checker, so no certificate was produced or verified.

## Counterexample

None found.

Note for the Reviewer: part 5's dichotomy at `n = 4`/`n = 5` is sharp. For `n = 4` the exact
infimum of `β_i(0)/(γa²)` is `0` (at `x_i = 3`, the others `≤ a`). For `n = 5` it is `-2/15`
(at `x_i = 7/3`).

HYPOTHESES: satisfied
REFUTATION: none
