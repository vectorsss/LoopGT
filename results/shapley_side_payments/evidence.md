# Evidence: shapley_side_payments

## Trust level

L1: the audit proves `shapleySidePayments` against the sealed Setup (below, "Audit"). The checks
below are L5 support, made before the proof.

## Exact-arithmetic checks

All in exact rational arithmetic (Python `fractions`).

1.  **Scaled formula.** On 1500 random games, `n = 2..6`, `x_i = ē_i / a` random rationals in
    `[0, 8n]` with denominators up to 4, the Shapley value of the scaled game
    `w(K) = Σ_{l∈K} g(x_l, |K|) + |K| Σ_{l∉K} max(x_l - 1, 0)`, computed by brute force over all
    coalitions, was compared with `min(x_i, n)²/2 + Σ_l max(x_l - n, 0) + D_n(x_i) - mean D_n`:
    0 mismatches.
2.  **Unscaled check.** On 600 random games, `n = 1..6`, random positive rational `ρ, δ, γ, π`,
    `ē_i` random rational multiples of `a` in `[0, 6n a]` (zero for about a fifth of the players),
    the characteristic function was computed from the flow cost of constant emissions,
    `v(K, 0, t) = (Σ_{i∈K} γ/2 (e_i - ē_i)² + |K| π/(ρ+δ) Σ_j e_j)/ρ`, with members at
    `max(0, ē_i - |K| a)` and outsiders at `max(0, ē_j - a)`. In every game and for every player,
    `φ_i(0, t)` (brute force) equals `W_i(e^I; 0, t) + τ_i`, with
    `W_i = (γ/2 (e^I_i - ē_i)² + π Σ_j e^I_j/(ρ+δ))/ρ`. The IDP at `t = 0` with `S^0 = 0`,
    `γ/2 (e^I_i - ē_i)² + ρ τ_i`, was negative in none of these games. That is consistent with
    part 5, since the random games rarely reach the negative region for `n ≥ 5`.
3.  **No side payment.** For `n = 2, 3` and every sorted `x` on the grid `{0, 1/2, ..., 2n}`, the
    side payments vanish only when all `x_i ≤ 1`, all `x_i ≥ n`, or all `x_i` are equal.
4.  **Sign of the IDP.** `min_x [min(x, n)²/2 + (1 - 1/n) D_n(x)]` on the grid of step `1/200` in
    `[0, n]`: `0` for `n = 2, 3, 4` (at `x = 0`); about `-0.1333` for `n = 5`, near `x = 7/3`,
    where the exact value is `-2/15`; `-0.917, -2.018, -3.438, -5.181, -7.25` for `n = 6..10`.
    A random search over whole profiles found the most negative IDP when the other players have
    `x_j ≤ 1`, which is the bound used in the proof.

Cheapest test that could have killed it: `n = 2`, `x = (0, X)` with `X ≥ 2`. By brute force
`w({1}) = X - 1`, `w({2}) = X - 1/2`, `w(I) = 2X - 2`, so `φ = (X - 5/4, X - 3/4)`. Own
cooperative flow costs are `(X - 2, 2 + X - 2)`, so `σ = (3/4, -3/4)`. The formula gives
`D_2(0) = 0`, `D_2(X) = -2·9/12 = -3/2`, mean `-3/4`, and `σ = (3/4, -3/4)`.

## Audit

`python -m loopgt audit pollution_shapley`, entry
`LoopGT.PollutionShapley.ShapleySidePayments.shapleySidePayments`: `proved`; axioms `propext`,
`Classical.choice`, `Quot.sound`; no literature axioms.

## Lean files

*   `Claims/ShapleySidePayments.lean`: definitions and the statement.
*   `Claims/ShapleySidePayments/Index.lean`: the properties of `D_n` (constant pieces, the
    slope bound, monotonicity, case of equality, bounds on `[1, n]`, `D_5(7/3) = -257/72`, and the
    floor `min(x, n)²/2 + (1 - 1/n) D_n(x) ≥ 0` for `n ≤ 4`).
*   `Claims/ShapleySidePayments/Formula.lean`: the Shapley value of the scaled game.
*   `Claims/ShapleySidePayments/Proof.lean`: scaling of the Setup's values, the cost of an optimal
    cooperative profile, the IDP, the order, the case of equality, the sign and the witnesses.

Hypotheses found unused: `0 ≤ x` in the lemmas of `Index.lean` and `Formula.lean` (they hold
for every real `x`); the claim itself uses the standing assumptions of `Game.Valid`.

## Searches

Web searches (December 2026): negative imputation distribution procedure, pollution, Shapley
value, side payments; Petrosjan-Zaccour 2003 with asymmetric players, corner solutions, binding
emission constraints and transfers; nonnegative IDP in linear-state differential games; Shapley
value side payments with heterogeneous emission constraints. None of the results treats the model
of [PZ03] with a binding emission bound, or the side payments or the sign of its IDP. The closest
results: Luqman et al. (2018), read in part (see `claim.md`), and Wu, Tur and Ye,
arXiv:2504.12059 (record in `sources.json`), a three-player hybrid pollution-control game (two
farsighted players, one myopic) with seasonal regime shifts. In round 1 its first sections were
read through a fetch agent, which reported that its results are derived for interior strategies
only; in round 2 its abstract page was read again: it builds a coalition-structure optimality
principle and a seasonal IDP, and its abstract mentions no binding emission bound, no Shapley value
of [PZ03] and no sign of an IDP. It is not cited in the claim.
