# Exact max-cost price of anarchy of symmetric affine congestion games for every N

**Statement.** For symmetric atomic congestion games with affine latencies
`a_e k + b_e` (`a_e, b_e >= 0`) and `N` players, the pure price of anarchy of
the maximum social cost is exactly `(5N + 1)/(2N + 2)` for every `N >= 3`,
`5/3` for `N = 2` and `1` for `N = 1`. The upper bound
`Max(A) <= (5N + 1)/(2N + 2) Max(P)` holds for every `N`; the lower bound for
`N >= 3` is the construction of Christodoulou and Koutsoupias (STOC 2005,
Theorem 8), and a five-facility game attains `5/3` for `N = 2`.

**Trust level.** L1: `symmetricMaxCostExact` is proved in Lean against the
sealed Setup, with the standard axioms only.

**Audit.** `python -m loopgt audit affine_congestion --only
LoopGT.AffineCongestion.SymmetricMaxCostExact.symmetricMaxCostExact`:
`proved`; axioms `propext`, `Classical.choice`, `Quot.sound`.

**Review level.** `draft`: the claim unit is not yet sealed or frozen. The
Setup is at level `human`.

**Why it matters.** Christodoulou and Koutsoupias left this case of their
Table 1 as the range `(5N + 1)/(2N + 2)` to `5/2`; their authors' version
asserts that the exact value is `(5N + 1)/(2N + 2)` and defers the proof to a
full version that we did not find. The claim closes the range with a short
proof that keeps, in each player's deviation to the optimal strategies, the
facilities it already uses, and combines it with the symmetric sum
inequality of their Theorem 3. It also shows that the asserted formula is
wrong for small games: two players give `5/3`, not `11/6`, which also raises
the published two-player lower bound `8/5`.

## Review record

Written by `auto-research` from the review and the record of its run. The reasons are in [review.md](review.md).

*   Round 1: `SIGNIFICANCE: INCREMENTAL`, `VERDICT: APPROVE`.
*   Review run: `20261202T160944Z-reviewer-claude-code-00ed` (backend `claude-code`, model `claude-opus-5-5`).
*   Refutation run: `20261202T160132Z-explorer-claude-code-afa5` (backend `claude-code`, model `claude-opus-5-5`): `HYPOTHESES: satisfied`, `REFUTATION: none`, in [review_refutation.md](review_refutation.md).
*   Unverified sources: none.
