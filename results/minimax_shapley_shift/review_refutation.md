# Refutation attempt: minimax_shapley_shift

Explorer run `20261203T224625Z-explorer-claude-code-c423`. I read only
`claim.md`, the Setup (`lean/LoopGT/Domains/PollutionShapley/Setup.lean`) and
the sealed challenge `Challenges/MinimaxCharacteristicFunction.lean` that
defines `minimaxCharFun`. I did not read the claim's Lean files or its other
result files. Scripts are in
`runs/20261203T224625Z-explorer-claude-code-c423/scripts/`. I ran them from
that directory with Python 3.14.3 and the standard library only (`fractions`,
`random`, `math`). scipy, mpmath and cvxpy are not installed.

## Reading

Let `G` be any valid game (`Game.Valid`: `n ≥ 1`, `ρ, δ, γ, π > 0`,
`ē_i ≥ 0`, `S^0 ≥ 0`). `InteriorEmissions` is not assumed. Let
`a = π/(γ(ρ+δ))`, `m_j = min(ē_j, a)` and
`s_i = π/(2ρ(ρ+δ)) (Σ_j m_j − n m_i)`.

*   (E) Some `eN` satisfies `Game.IsConstantFNE G eN`.
*   For every `eN` with `IsConstantFNE G eN`:
    1.  for all `i` and all real `S`, `t`, including `S < 0` and `t < 0`
        because the claim says "all `S`, `t`":
        `minimaxShapley i S t = G.shapley eN i S t + s_i`. Here
        `minimaxShapley` is the Setup's Shapley formula applied to
        `minimaxCharFun`. A singleton gets its guaranteed cost under `v^M` and
        its Nash cost under `v`.
    2.  for every emission profile `eI`, admissible or not, every `i` and
        every real `t`: `β^M_i(t) = β_i(t) + ρ s_i`, where `β` is `Game.idp`
        with `derivWithin … (Set.Ici 0)`.
    3.  `(∀ i S t, φ^M_i = φ_i)` holds exactly when `(∀ i, ē_i ≥ a)` or
        `(∀ i j, ē_i = ē_j)`.
*   (W) Some valid game has `s_i ≠ 0` for some `i`. The claim's example is
    `n = 2`, `ρ = δ = γ = π = 1`, `ē = (0, 1)`, with `s = (1/8, −1/8)`.

I read "for every such `eN`" as a universal quantifier. It has content only if
the constant FNE is unique, and a second one would break the identity
`m_j = ē_j − e^N_j`. So I tested uniqueness separately. I found no other
reading that changes what has to be tested.

## Instances that satisfy the hypotheses

The claim's own example satisfies every hypothesis: `n = 2`,
`ρ = δ = γ = π = 1`, `ē = (0, 1)`, `S^0 = 0`. Here `a = 1/2`,
`eN = (0, 1/2)` and `m = (0, 1/2)`. At `S = 0` I computed exactly:

*   `v({0}) = 1/4`, `v({1}) = 3/8`, `v(I) = 1/2`, so `φ = (3/16, 5/16)`;
*   `v^M({0}) = 1/2`, `v^M({1}) = 1/8`, `v^M(I) = 1/2`, so
    `φ^M = (5/16, 3/16)`.

So `φ^M − φ = (1/8, −1/8) = s`. This also confirms the witness (W), and it is
a case where part 3's condition fails and the Shapley values do differ.

(E): `eN_i = max(0, ē_i − a)` is a constant FNE. Player `i`'s cost against
constant others is a constant plus
`∫ e^{−ρ(τ−t)} [γ/2 (e_i − ē_i)² + γ a e_i] dτ`. Its pointwise minimiser on
`[0, ē_i]` is unique. `scripts/nash_unique.py` checks exactly, over a rational
grid of candidates, that this minimiser is the only constant that survives
every grid deviation.

## Attempts

1.  `scripts/shapley_exact.py`, run as
    `python3 -I scripts/shapley_exact.py 20261204 3000` and
    `python3 -I scripts/shapley_exact.py 99 3000`. Each run tests 3000 random
    valid games, exactly in `Fraction`:
    *   `n` from 1 to 6, and `ρ, δ, γ, π` in `{1} ∪ {p/q : 1 ≤ p, q ≤ 9}`;
    *   `ē_i` drawn half the time from `{0, a/3, a/2, a, 2a, n a}`, the
        boundary and tie values, and otherwise as `(p/q)·a`;
    *   in 15% of the games all `ē_i` are equal;
    *   `S` in `[−20, 20]` with denominators up to 5.

    For each game the script builds `v` and `v^M` on every coalition and
    applies the Setup's Shapley formula to both. The coalition values are
    exact costs at constant profiles: the members at `max(0, ē_i − |K| a)`,
    and the outsiders at `eN` for `v` or at `ē` for `v^M`. The script then
    checks three things: part 1 against `s_i`, part 3's "if and only if", and
    `v(I) = v^M(I)`. For `n ≤ 3` it also checks a sample of about 5% of the
    coalitions: no constant member profile on a rational grid of 9 points per
    member beats the stated optimum. Results:
    *   seed 20261204: 1693 games with `s ≠ 0`, **0 failures**;
    *   seed 99: 1690 games with `s ≠ 0`, **0 failures**.
2.  `scripts/simulate_paths.py`, run as
    `python3 -I scripts/simulate_paths.py 7 40`. This is floating point, L5.
    It checks that the infimum and supremum in `coalitionValue`, `worstCost`
    and `minimaxCharFun` are attained at the constant profiles used in
    attempt 1. For non-constant paths the script computes costs piece by
    piece from the explicit solution of `Ṡ = E − δS`. This calculation does
    not use the claim's pointwise argument. Setup of the test:
    *   40 random games, `n ≤ 4`, parameters in `[0.1, 2]`, `ē_i` from
        `{0, a, U(0, 3a)}`;
    *   every coalition, with outsiders at `eN` and at `ē`;
    *   piecewise-constant paths on 12 pieces, random, bang-bang or ramps,
        some of them improved by coordinate descent.

    Results:
    *   minimum of `(path cost − claimed optimum)/|optimum|`: `0.000e+00`. No
        member path beat the constant optimum.
    *   maximum of `(cost with outsider path − cost with outsiders at ē)/|·|`:
        `0.000e+00`. No outsider path hurt the coalition more than `ē` did.
3.  Part 2, by argument. Part 1 gives `φ^M(S, t) = φ(S, t) + s_i` for all real
    `S`, `t`, with `s_i` constant. So along any `coopStock eI` the two
    functions of `τ` differ by a constant. Their `derivWithin (Set.Ici 0)`
    values are then equal wherever either one is differentiable. Where
    neither is differentiable, both are `0` in Mathlib, and that includes
    `t < 0`, where the filter `𝓝[Ici 0 \ {t}] t` is `⊥`. Hence
    `β^M_i − β_i = ρ s_i` for every `eI` and `t`. This step needs no number,
    so I did not sample it.
4.  Degenerate cases:
    *   `n = 1`: `s = 0`, and part 3's condition holds trivially.
    *   All `ē_i = 0`: `m = 0` and `s = 0`.
    *   All `ē_i ≥ a`: `m_i = a` and `s = 0`.
    *   `ē_i = a` exactly, at the boundary.
    *   Equal `ē_i < a`, the second branch of part 3.
    *   Negative `S`: the coalition costs are affine in `S`, with slope
        `|K|π/(ρ+δ)` whatever the paths, so the difference does not depend
        on `S`.

    The exact runs of attempt 1 cover all of these, and none fails.

## Counterexample

None found. No domain checker applies, and I wrote no certificate.

HYPOTHESES: satisfied
REFUTATION: none
