Written by agents, not reviewed by a human.

# Findings on the source of `affine_congestion`

Source: G. Christodoulou and E. Koutsoupias, *The price of anarchy of finite
congestion games*, STOC 2005 ([CK05]). Entries come from
`setup_review.md`, `setup_review_agent.md` and `calibration.md`.

## Theorems 1, 3, 5 and 7 are proved for `f_e(k) = k`

*   **Where**: Section 1.1, Section 2, and the proofs of Theorems 1, 3, 5
    and 7.
*   **Found**: a proof that differs from its statement. The theorems are
    stated for linear latencies `f_e(k) = a_e k + b_e` with `a_e, b_e ≥ 0`;
    the proofs are written for `f_e(k) = k`, and the text says that they
    extend to the general case. The extensions are re-derived in both Setup
    reviews and proved in Lean with `a_e` and `b_e` kept. For Theorem 5 the
    extension holds with the same number of players `N`, without the paper's
    device of adding players, and the Cauchy-Schwarz step can be replaced by
    `2 s t ≤ s² + t²` with `s = √(5N/2)`.
*   **Lean target**: `sumUpperBound`, `symmetricSumUpperBound`,
    `maxUpperBound`, `symmetricMaxUpperBound`.

## Theorem 6 is proved along `N = k^2 - k + 1`

*   **Where**: Theorem 6 and its proof.
*   **Found**: a proof that differs from its statement. The statement is
    `Ω(√N)` for the number of players `N`; the construction has
    `N = k^2 - k + 1` players and ratio `k`.
*   **Lean target**: `maxLowerBound`.

## Lower-bound constructions with weights

*   **Where**: the proofs of Theorems 4, 6 and 8.
*   **Found**: a statement that holds more generally. The constructions use
    `α_1` and `α_2` copies of a facility with `f(k) = k`, and in Theorem 6
    private strategies of `k` such facilities; with the affine latencies of
    Section 2 one facility of slope `α_1`, `α_2` or `k` does the same, and
    the ratios are attained exactly.
*   **Lean target**: `symmetricSumLowerBound`, `maxLowerBound`,
    `symmetricMaxLowerBound`.

## Theorem 8 holds for `N ≥ 3`

*   **Where**: Theorem 8 and its proof.
*   **Found**: an unstated assumption. The theorem names no range of `N`.
    The construction needs `(N - 3) α_1 = (N - 2)(N + 5)/2 · α_2` with a
    positive optimal cost, which holds exactly when `N ≥ 3`; for `N = 1` the
    value `(5N + 1)/(2N + 2) = 3/2` is false, since a one-player game has
    ratio `1`.
*   **Lean target**: `symmetricMaxLowerBound`.

## Formulas read from the extracted text

*   **Where**: Lemma 1; the end of the proof of Theorem 5; the alternative
    strategies in the proof of Theorem 6; the index ranges in the proof of
    Theorem 8; the definition of `f_e` in Section 2.
*   **Found**: typographic inconsistencies in the text as extracted from the
    PDF, read by both Setup reviews as follows. Lemma 1 reads
    `β(α + 1) ≤ 5/3 α² + 1/3 β²`, which fails at `α = 0`, `β = 1`; its use in
    Theorem 1 needs `β(α + 1) ≤ 1/3 α² + 5/3 β²`. Theorem 5 ends with
    `(1 + 5/2 N) Max(P)`, where the line before gives `(1 + √(5N/2)) Max(P)`.
    Theorem 6's alternative strategy `{f_{1, i-1 k}}` needs
    `{f_{1, ⌈(i-1)/(k-1)⌉}}`. Theorem 8's "for all `j = 1`" and "for all
    `j, k = 1`" need `j ≠ 1` and `j, k ≠ 1`. Section 2 says that `f_e` is
    associated with facility `j`, for `e`.
*   **Lean target**: none; no statement uses these formulas.
