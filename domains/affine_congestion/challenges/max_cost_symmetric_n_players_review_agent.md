# Challenge review: `affine_congestion@max_cost_symmetric_n_players`

Reviewer: Setup Reviewer (agent), run `20261202T141303Z-setup_reviewer-claude-code-d5be`.

Question Q2: "For symmetric games of the Setup with exactly $N$ players, what is the pure
price of anarchy of the maximum social cost, as a function of $N$?"

Unit: `domains/affine_congestion/challenges/max_cost_symmetric_n_players.json` and
`lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostSymmetricNPlayers.lean`.

Order of work: I wrote down what a faithful statement must say from the question alone
(run directory, `notes_question.md`). Then I read the cited source in full before opening the
Lean file (`notes_baselines.md`): G. Christodoulou and E. Koutsoupias, *The price of anarchy of
finite congestion games*, STOC 2005, pp. 67-73, the proceedings PDF in `notes/sources/ck2005.pdf`.
I re-derived the Theorem 8 construction myself. I also downloaded and read the authors' version,
https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf (11 pages), to check what the JSON file
and the docstrings say about it. https://doi.org/10.1145/1060590.1060600 redirects to the ACM
Digital Library page of the paper.

## What the source proves

*   Upper bound, Theorem 7 (proceedings, p. 71; Theorem 6 of the authors' version): "The pure
    price of anarchy of symmetric linear congestion games for the maximum social cost is at most
    5/2." It holds for every number of players N. The proof gives
    `N c_1(A) ≤ Σ_e n_e(P)(n_e(A)+1) ≤ (1/3) Sum(A) + (5/3) Sum(P) ≤ (5/2) Sum(P) ≤ (5/2) N Max(P)`
    for every pure Nash equilibrium A and every profile P. I checked that it carries over to
    affine latencies `a_e k + b_e` with `a_e, b_e ≥ 0`. The sealed calibration target
    `Stmt_symmetricMaxUpperBound` states it that way. In the form `(5N + c)/(2N + 2)` it is `c = 5`.
*   Lower bound, Theorem 8 (proceedings, p. 71; not in the authors' version): "There are instances
    of symmetric congestion games for which the price of anarchy is (5N+1)/(2N+2), for maximum
    social cost." The construction needs `(N−2)(N+5)/2 · α_2 = (N−3) α_1`. For example, take
    `α_1 = (N−2)(N+5)` and `α_2 = 2(N−3)`. Then `c_1(A) = (N−1)(N−2)(5N+1)` and
    `c_j(P) = (N−1)(N−2)(2N+2)`, so the ratio is `(5N+1)/(2N+2)`. Player 1 has the largest cost,
    because `N(N−2)(5N−7) ≤ (N−1)(N−2)(5N+1)`. A nondegenerate solution exists exactly when
    `N ≥ 3`; at `N = 3`, `α_2 = 0` and the ratio is `2 = 16/8`. P does not need to be optimal,
    because `opt ≤ Max(P)`. In the form `(5N + c)/(2N + 2)` this is `c = 1`, for `N ≥ 3`.
*   Table 1 (p. 68) gives the symmetric MAX entry as `(5N+1)/(2N+2) ··· 5/2`. The authors' version,
    after its Theorem 6, says: "In fact, the exact price of anarchy is (5N + 1)/(2N + 2), something
    less than 5/2, but we leave the details for the full version of this work." Its Theorem 3 is
    stated "for both the maximum and the average social cost". The proceedings' Theorem 4 names
    only the average social cost. Every claim the Lean module docstring makes about the authors'
    version matches what I read there.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| `lower`, `RaisesLowerBoundInLimit`, `Rat` | `lowerBaseline = 1`, i.e. `PoA(N) ≥ (5N+1)/(2N+2)` for every `N ≥ 3` | Theorem 8, p. 71: `(5N+1)/(2N+2)`; construction valid exactly for `N ≥ 3` (re-derived) | right |
| `upper`, `LowersUpperBound`, `Rat` | `upperBaseline = 5`, i.e. `PoA(N) ≤ (5N+5)/(2N+2) = 5/2` for every `N ≥ 3` | Theorem 7, p. 71: `≤ 5/2` for every `N` (and so for `N ≥ 3`) | right |

## Definitions and statements

| Definition | Source reference | Verdict | Note |
|---|---|---|---|
| Module docstring | Q2; [CK05] §2, Table 1, Theorems 7, 8; authors' version Theorems 3 and 6 and the remark after Theorem 6 | right | I checked every quotation and theorem number against both PDFs. The `N = 1` remark is correct: with one player, a Nash equilibrium is a best strategy, so the ratio is 1. |
| `lowerBaseline : ℝ := 1` | Theorem 8 | right | `(5N+1)/(2N+2)`, `N ≥ 3`. It matches the sealed `Stmt_symmetricMaxLowerBound`. |
| `upperBaseline : ℝ := 5` | Theorem 7 | right | `(5N+5)/(2N+2) = 5/2` at every `N`. |
| `symMaxExceeds G r` | §2, the definition of the PoA for Max | right | `maxExceeds G ((5n + r)/(2n + 2))` with `n = G.numPlayers`. `2n + 2 > 0`, so the threshold increases strictly with `r`. On valid games, `maxExceeds G t` gets weaker as `t` decreases, because `Max(P) = ⨆ i, c_i(P) ≥ 0` (the latencies are nonnegative and `Valid` gives at least one player). So `symMaxExceeds G r` gets weaker as `r` decreases, as `LoopGT.Core` requires. |
| `lower c` | Q2, lower side | right | Unfolds to: `1 < c`, and for every `N ≥ 3` and every `b < c`, some valid game with `G.IsSymmetric ∧ G.numPlayers = N` has a pure Nash equilibrium `A` and a profile `P` with `Max(A) > (5N+b)/(2N+2) · Max(P)`. That is exactly `PoA(N) ≥ (5N+c)/(2N+2)` for every `N ≥ 3` with `c > 1`. The condition fixes the number of players, and `symMaxExceeds` reads the same `numPlayers`, so instances with another `N` are not counted. |
| `upper c` | Q2, upper side | right | Unfolds to: `c < 5`, and every valid symmetric game with `n ≥ 3` players, every pure Nash equilibrium `A` and every profile `P` satisfy `Max(A) ≤ (5n+c)/(2n+2) · Max(P)`. That is exactly `PoA(N) ≤ (5N+c)/(2N+2)` for every `N ≥ 3` with `c < 5`. |
| Symmetric (`Game.IsSymmetric`, Setup) | §2: `Σ_i = Σ` | right | From the sealed Setup. Not reviewed again. |
| Pure Nash, Max, latencies (Setup) | §2 | right | From the sealed Setup: weak inequalities, pure strategies, affine latencies. Not reviewed again. |
| Imports | — | right | `public import LoopGT.Domains.AffineCongestion.Setup` only. The Setup brings the Core. |
| JSON file | — | right | `kind: bound`. The predicates `RaisesLowerBoundInLimit` / `LowersUpperBound` and the type `Rat` match the Lean definitions. Both baselines cite [CK05] with the right theorem, page and DOI. The note "Theorem 6 of the authors' version" for the upper bound is correct. |

Checks against trivial solutions:

*   Non-vacuity of `upper`: the condition `IsSymmetric ∧ 3 ≤ numPlayers` admits valid games, for
    example the instances that `Stmt_symmetricMaxLowerBound` provides at `N = 3`, or a 3-player
    game with one facility and one common strategy. So no `c` satisfies `upper` because the
    family is empty.
*   No trivial `lower`: `maxExceeds` holds at every threshold only if some profile `P` has
    `Max(P) = 0` while a Nash equilibrium `A` has `Max(A) > 0`. In a valid symmetric game,
    `Max(P) = 0` means every facility used in `P` has `a_e = b_e = 0`, or the strategy is empty.
    A player with positive cost at `A` could then switch to its strategy in `P` (symmetry makes
    it available) at cost 0. So `A` would not be Nash. The Setup's docstring makes the same
    observation. The quantity is not constant either: the sealed `Stmt_symmetricMaxLowerBound`
    gives ratios up to `(5N+1)/(2N+2)`, while the one-strategy games have ratio 1.
*   A side with a certificate: none, so there is no checker to review.
*   `lake build LoopGT.Domains.AffineCongestion.Challenges.MaxCostSymmetricNPlayers`: build
    completed successfully.

## Required changes

none

## Suggestions

1.  The module docstring says "Both `lower c` and `upper c` hold exactly when
    `PoA(N) = (5N + c) / (2N + 2)` for every `N ≥ 3`". Strictly, this holds only for `1 < c < 5`,
    because the two definitions also require `c > 1` and `c < 5`. For example, with `c = 1`
    `lower 1` is false whatever `PoA` is. Adding "for `1 < c < 5`" would make the sentence exact.
2.  The one-parameter form `(5N + c)/(2N + 2)` with a uniform `c` cannot record two other kinds
    of progress. One is an improvement at a single `N`, such as the exact value of `PoA(3)`. The
    other is an improvement that is better only for large `N`, such as `5/2 − O(1/N²)` from below.
    If the owner wants them counted, they would be separate challenges, for example one with
    `N` fixed. This one does not need to change.

## Open choices

*   **The form of the answer.** The question asks for `PoA(N)` "as a function of `N`". The
    challenge measures progress by a single rational `c` in `(5N + c)/(2N + 2)`, uniformly over
    `N ≥ 3`. This is the form both published bounds take (`c = 1` and `c = 5`), and the authors'
    unproven remark says the answer is `c = 1`. Every solution is a real improvement for every
    `N ≥ 3`. Improvements that do not fit this form are not counted (Suggestion 2).
*   **The range `N ≥ 3`** on both sides. Theorem 8 is available only from `N = 3` on, and
    `N = 1` is settled (ratio 1). `N = 2`, where the source gives no maximum-cost value in the
    proceedings, is excluded from both sides. This is stated in the module docstring.
*   **PoA as the supremum over all profiles `P`** rather than the optimum. This is the Setup's
    `maxExceeds`, which is equivalent to `Max(A)/opt` for nonnegative thresholds, as the Setup
    explains. It is not a choice of this unit.
*   **Affine latencies.** Theorem 7's proof is written for `f_e(k) = k`, and the source says it
    extends to `a_e k + b_e`. The sealed Setup takes affine latencies, and I checked the
    extension for this theorem. This is not a choice of this unit.

## Doubts for a human

none

VERDICT: APPROVE
