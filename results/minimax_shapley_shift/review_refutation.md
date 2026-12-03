# Refutation attempt: minimax_shapley_shift

Explorer run `20261203T023714Z-explorer-claude-code-6220`. Scripts in
`runs/20261203T023714Z-explorer-claude-code-6220/scripts/`, run from that directory with
Python 3.12.9, sympy 1.14.0, mpmath 1.3.0.

Process note: before starting, I opened `results/minimax_shapley_shift/evidence.md` and
`result.json` while listing the result's files. `agents/prompts/refutation.md` asks the Explorer
not to read them. I did not reuse anything from them. The scripts below compute the optima by
exact search over candidate points, not from the claim's closed forms, and check the cost formula
against the Setup's definition by quadrature. I did not read `Claims/` or `notes/`, or the runs of
other agents.

## Reading

Hypotheses: a game `G` with `Game.Valid` (`n ≥ 1`, `ρ, δ, γ, π > 0`, `ē_i ≥ 0`, `S^0 ≥ 0`).
There is no other hypothesis. In particular, an emission bound may bind.

Conclusion, with every quantifier:

0.  There exists `eN` with `IsConstantFNE G eN`. Then, for every such `eN`:
1.  for all `i`, all real `S` and all real `t`,
    `minimaxShapley i S t = shapley eN i S t + s_i`, where
    `s_i = π/(2ρ(ρ+δ)) (Σ_j m_j - n m_i)`, `m_j = min(ē_j, a)` and `a = π/(γ(ρ+δ))`;
2.  for every emission profile `eI` (not even required to be admissible), all `i` and all real
    `t`, `β^M_i(t) = β_i(t) + ρ s_i`;
3.  `(∀ i S t, φ^M_i = φ_i)` holds if and only if
    `(∀ i, ē_i ≥ a) ∨ (∀ i j, ē_i = ē_j)`.
4.  Moreover, some valid game has some `s_i ≠ 0`. The claimed example is `n = 2`,
    `ρ = δ = γ = π = 1`, `ē = (0, 1)`, with `s = (1/8, -1/8)`.

I tested "all `S`, `t`" in its widest reading, including `S < 0` and `t < 0`, where the Setup's
`IsConstantFNE` says nothing. I took `v^M` as the challenge defines it: the inf-sup, with
singletons at their own guaranteed cost. I took `v` as the Setup defines it: singletons at their
Nash cost.

An independent derivation, as a reader would make it. By Fubini, the cost of `K` is
`Σ_{i∈K} ∫ e^{-ρ(τ-t)} γ/2 (e_i-ē_i)² dτ + |K|π S/(ρ+δ) + |K|π/(ρ+δ) ∫ e^{-ρ(τ-t)} Σ_j e_j dτ`.
This gives the following facts:

*   the optimal members' emissions are `max(0, ē_i - |K|a)` pointwise, whoever the outsiders are;
*   the outsiders' worst reply is `ē_j`, for any path of `K`, because the weight `|K|π/(ρ+δ)` is
    positive;
*   `eN_i = max(0, ē_i - a)`;
*   `v^M(K) - v(K) = |K| π/(ρ(ρ+δ)) Σ_{j∉K} m_j`, including singletons;
*   the Shapley value of that difference game is `s_i`.

This agrees with the claim's sketch. None of the steps needs `S ≥ 0` or `t ≥ 0`, and the constant
equilibrium is unique. Part 2 follows from part 1, because `derivWithin` of a function plus a
constant equals `derivWithin` of the function, differentiable or not. Part 3 follows because all
`s_i = 0` exactly when all `m_i` are equal. That happens when every `m_i = a` (every `ē_i ≥ a`).
Otherwise some `m_i = ē_i < a`, and then equality forces every `ē_j = ē_i`.

## Instances that satisfy the hypotheses

*   The smallest: `n = 1`, `ρ = δ = γ = π = 1`, `ē = (0)`, `S^0 = 0`. Here `eN = (0)` and `s = (0)`.
*   The claim's example: `n = 2`, `ρ = δ = γ = π = 1`, `ē = (0, 1)`, `S^0 = 0`. Here `a = 1/2`,
    `eN = (0, 1/2)` and `m = (0, 1/2)`. The exact Shapley values from the factorial formula give
    `φ^M - φ = (1/8, -1/8)`, equal to the claimed `s` (`scripts/exact_shapley.py`, first output
    line). In this game the first player's emission bound binds.

## Attempts

1.  `python3 -I scripts/exact_shapley.py` (seed `20261203`, 400 random games, about 2 minutes)
    checks parts 1 and 3 in exact rationals (`fractions.Fraction`) as follows:
    *   It finds each coalition's optimum, the outsiders' worst replies and the Nash emissions by
        exact search over candidate points: the box corners and the clipped stationary point for
        members, the corners `{0, ē_j}` for outsiders. It does not use the claim's formulas.
    *   It checks that `v^M` is not lowered by any members' corner choice.
    *   It computes both Shapley values from `Game.shapley`'s factorial formula and compares
        `φ^M - φ` with `s_i`, and `[all equal] ⇔ [condition of 3]`. It also checks that the two
        games give the grand coalition the same value.

    The instances:
    *   the grid: three parameter sets, `(ρ, δ, γ, π) = (1, 1, 1, 1)`, `(1/3, 2, 5, 7/2)` and
        `(3, 1/10, 1/2, 1/7)`;
    *   for each, `n = 1..4` and every `ē ∈ {0, 1/4, 1/2, 3/4, 1, 2}^n`. These values include 0,
        ties, and values below, at and above `a` when `a = 1/2`;
    *   for each, `S ∈ {0, 5/2, -3}`;
    *   in total 13,986 instances, of which 9,546 have some `s_i ≠ 0`, with no failure;
    *   400 random games: `n = 1..6`, random positive rationals, and `ē_i` drawn as `0`, exactly
        `a`, a repeat of an earlier `ē_j`, or a rational multiple of `a` in `[0, 3a]`, with
        `S ∈ [-10, 10]`. No failure.
2.  `python3 -I scripts/definition_check.py` (seed 7, 60 random games with `n ≤ 4`,
    `S ∈ [-5/2, 5]`, `t ∈ [-2, 4]`) uses mpmath at 30 digits, so it supports the result at L5 and
    is not a proof. It evaluates the Setup's `coalitionCost` by quadrature of its integrand, with
    `stock` solved exactly on each piece of piecewise-constant, time-varying admissible paths. It
    checks four things:
    *   (A) For constant profiles, the quadrature agrees with the closed form of attempt 1 within
        6.3e-30 (120 cases).
    *   (B) No time-varying members' path beats `max(0, ē_i - |K|a)`, with the outsiders at `eN`
        or at `ē` (360 cases). The minimum gap is -2.5e-32: quadrature rounding where a random
        path equals the optimum.
    *   (C) No time-varying outsiders' path raises `K`'s cost above the cost with the outsiders at
        `ē`, for random member paths (84 cases, minimum gap 0).
    *   (D) No unilateral time-varying deviation beats `eN` (120 cases, minimum gap -2.5e-32,
        which is rounding).
3.  `python3 -I scripts/idp_check.py` checks part 2 symbolically (sympy) on the game
    `ρ = δ = γ = π = 1`, `ē = (0, 1, 1/3)`, `S^0 = 2`. It uses a non-constant `eI`,
    `eI_j(τ) = ē_j(1 + sin τ)/2`, and `φ`, `φ^M` from the exact Shapley values (affine in `S`).
    For every player, `β^M - β` simplifies to exactly `ρ s_i = (5/24, -1/6, -1/24)`.
4.  By hand:
    *   `n = 1`: `s = 0`, and the condition of part 3 holds trivially.
    *   All `ē_i = 0`: `m = 0` and `s = 0`.
    *   `ē_i = a` exactly: `m_i = a`, the boundary case of "`≥`", which is covered in the grid.
    *   Negative `S` and `t`: neither the derivation nor the tests need a sign.
    *   Non-admissible `eI` in part 2: part 1 holds for every real stock, so the shift persists.
    *   Points where `φ` is not differentiable: Lean's `derivWithin` is 0 for both `φ` and
        `φ + s`, so the difference is still `ρ s_i`.

The domain has no certificate checker (`domain.json` lists none), so there is no certificate to
run `python -m loopgt verify` on.

## Counterexample

none found

HYPOTHESES: satisfied
REFUTATION: none
