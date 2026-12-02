# Challenge review: `affine_congestion@max_cost_sqrt_constant`

Run: `runs/20261202T140332Z-setup_reviewer-claude-code-185a` (Setup Reviewer,
unattended). Notes written before the Lean file was opened:
`runs/20261202T140332Z-setup_reviewer-claude-code-185a/notes_before_lean.md`.

Files reviewed:

*   `domains/affine_congestion/challenges/max_cost_sqrt_constant.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostSqrtConstant.lean`

Sources read: [CK05] proceedings, `notes/sources/ck2005.pdf`, in full (page 70
also rendered as an image to read the last line of the proof of Theorem 5);
the authors' full version, https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf,
Section 3.3 (Theorems 4 and 5). The DOI https://doi.org/10.1145/1060590.1060600
redirects to https://dl.acm.org/doi/10.1145/1060590.1060600.

Checks run:

*   `lake build LoopGT.Domains.AffineCongestion.Challenges.MaxCostSqrtConstant`:
    build completed successfully.
*   `loopgt.core.challenges.load(...)`: the JSON file parses, both sides
    `Rat`, predicates `RaisesLowerBoundInLimit` (lower) and
    `LowersUpperBound` (upper), no certificate.
*   `python -m loopgt status`: ledger OK. `python -m loopgt freeze check`:
    frozen files OK.

## The question and the statement

Q1 asks for the constant `c` with `PoA(N) = (c + o(1)) √N`, where `PoA(N)` is
the pure price of anarchy of the maximum social cost over the games of the
Setup with `N` players ([CK05], Section 2: `Max(A) = max_i c_i(A)`, worst case
over pure Nash equilibria of `Max(A) / opt`, `opt = min_P Max(P)`).

`scaledMaxExceeds g G r := maxExceeds G (r * √n + g n)` with `n` the number of
players of `G`, and `maxExceeds G t` says that a pure Nash equilibrium `A` and a
profile `P` of `G` satisfy `t * Max(P) < Max(A)`. On a valid game this is
`PoA(G) > t` (a profile `P` with `Max(P) = 0` forces every facility of each
`P_i` to have `a_e = b_e = 0`, so every pure Nash equilibrium has `Max(A) = 0`
too, and no `t` is exceeded; the ratio is never infinite).

*   `lower c` unfolds to: some `g` with `g N / √N → 0` such that for every
    `N ≥ 1`, `1 < c` and every `b < c` is exceeded by a valid game with `N`
    players at the threshold `b √N + g N`. That is `PoA(N) ≥ c √N + g N` for all
    `N ≥ 1`. Conversely, if `liminf PoA(N)/√N ≥ c`, then
    `g N := min 0 (PoA(N) − c √N)` is `o(√N)` (`PoA(N)` is finite, at most
    `1 + √(5N/2)`) and witnesses `lower c`. So `lower c ⟺ c > 1 ∧
    liminf PoA(N)/√N ≥ c`: a better lower bound on the constant.
*   `upper c` unfolds to: `c < √(5/2)` and some `g = o(√N)` with
    `Max(A) ≤ (c √n + g n) Max(P)` for every valid game, pure Nash equilibrium
    `A` and profile `P`. With `g N := max 0 (PoA(N) − c √N)` the converse holds
    as above, so `upper c ⟺ c < √(5/2) ∧ limsup PoA(N)/√N ≤ c`: a better upper
    bound on the constant.
*   Both together hold exactly when `PoA(N)/√N → c`, which is the question.
*   Monotonicity (`lean/LoopGT/Core.lean`): `r * √n + g n` is nondecreasing in
    `r`, and on a valid game `Max(P) ≥ 0` (`a_e, b_e ≥ 0`), so `maxExceeds G t`
    gets weaker as `t` decreases. `scaledMaxExceeds g G r` therefore gets weaker
    as `r` decreases. The module docstring states this argument correctly.
*   No trivial solution: the condition `numPlayers = N` admits a valid game for
    every `N ≥ 1`, and `True` admits every valid game (`Stmt_nonempty`); the
    quantity is not constant. The CK05 construction padded with dummy players
    gives `liminf PoA(N)/√N = 1` exactly (at `N = k² + k − 1` the padded value is
    `k < √N`), so no `c > 1` follows from it. The upper side is not satisfied by
    any `c < √(5/2)` known to me (literature search below).
*   The vacuity rule for `LowersUpperBound` does not apply to a solution
    (`loopgt/core/lean_audit.py`, step 5), and valid games exist anyway.
*   Imports: only `LoopGT.Domains.AffineCongestion.Setup` (which brings Mathlib
    and the Core). The Setup is sealed (`sealed.lock`) and frozen (`FROZEN`).

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| lower (`RaisesLowerBoundInLimit`, `Rat`) | `lowerBaseline = 1` | [CK05] Theorem 6 (full version Theorem 5): for `N = k² − k + 1` players, a game with a pure Nash equilibrium of `Max(A) = k²` and `Max(P) = k` (identity latencies, valid in the Setup), ratio `k = √N + O(1)`, so `c ≥ 1`. Holds for all `N` by padding. Also proved in the Setup as the calibration target `Stmt_maxLowerBound`. | right |
| upper (`LowersUpperBound`, `Rat`) | `upperBaseline = √(5/2)` | [CK05] Theorem 5 (full version Theorem 4), last line of its proof, `c_1(A) ≤ (1 + √(5/2 N)) Max(P)` (radical confirmed on the rendered page 70), so `PoA(N) ≤ √(5/2) √N + 1` and `c ≤ √(5/2)`. The proof is written for `f_e(k) = k`; the paper says it extends to affine latencies, and the bound with the same `N` holds for affine latencies (weighted Cauchy-Schwarz; proved in Lean as `maxCost_le_of_isPureNash`, `Lemmas/UpperBounds.lean`). | right |

The JSON citations name the right theorems, the right values, the right
numbering of both versions, and working links.

Literature: one web search for a later improvement of either constant found
none (only CK05 and works on the sum cost or on symmetric games), in line with
the Modeler's search (`notes/affine_congestion_max_cost_sqrt_constant_modeler_decisions.md`).

## Earlier round

The previous review (run `20261202T135753Z-setup_reviewer-claude-code-c736`)
required one wording change: the docstring of `upperBaseline` claimed that the
proceedings print the last line of the proof without the square root. The
docstring now says that both versions print `(1 + √(5/2 N)) Max(P)`, which the
rendered page confirms. Resolved.

## Required changes

none

## Suggestions

1.  The docstring of `lowerBaseline` could note that the alternative strategy
    of [CK05]'s construction is printed `A_i = {f_{1,⌈(i−1)/k⌉}}` in the
    full version's extracted text; only `⌈(i−1)/(k−1)⌉` gives loads `k` and an
    equilibrium. The ratio `k` is unaffected, and the Setup's
    `Stmt_maxLowerBound` already proves the construction, so this is
    informational only.
2.  The docstrings could point to the Lean proofs of both baselines in the
    sealed domain (`Stmt_maxLowerBound`, `maxCost_le_of_isPureNash`), so a
    solver sees that the baselines are machine-checked.

## Open choices

1.  Asymptotic form: an error term `g = o(√N)` of any sign, chosen by the
    solution and quantified outside the Core predicate (as `C` in
    `Stmt_maxUpperBound`). The source's question has only the asymptotic
    constant, so this is the faithful reading; a per-`N` bound `c √N` would ask
    more than the question.
2.  Lower side as a `liminf` (a bound for every `N ≥ 1`), not a `limsup`
    (infinitely many `N`). Chosen so that the two sides pin the limit. Padding
    with dummy players makes `PoA(N)` nondecreasing, so a construction on a
    sparse set of `N` with gaps `o(N)` still gives the `liminf`.
3.  Values are `Rat`, as the challenge framework allows (`Rat`, `Int`, `Nat`).
    If the true constant is irrational (the baseline `√(5/2)` is), no single
    solution states it exactly; solutions approach it from both sides with
    rationals. This is a limitation of the framework, not of this file.
4.  `PoA(N)` compares a pure Nash equilibrium with every profile `P` rather
    than with `opt`; for `t ≥ 0` the two agree, since the optimum is attained.

## Doubts for a human

none

VERDICT: APPROVE
