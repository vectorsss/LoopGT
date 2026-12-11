# Evidence: unanimity_restores_possibility

## Trust level

L1: `unanimityRestoresPossibility` is proved in Lean against the sealed Setup.

```
python -m loopgt audit budget_aggregation --only \
  LoopGT.BudgetAggregation.UnanimityRestoresPossibility.unanimityRestoresPossibility
status: proved; axioms: propext, Classical.choice, Quot.sound
```

Review level of the claim unit: `draft`. The Setup is at level `agent`.

## The mechanisms

All are of one kind (`Rule.lean`). Fix a *default* and some *axes*. Along each
axis the voters' ideal divisions have coordinates `x_1, ..., x_n`; the outcome
has the point of `[min x_i, max x_i]` nearest to the default. So the outcome
leaves the default along an axis only as far as every voter wants it to. It is
the coordinate-wise median of the `n` reports and `n - 1` copies of the
default. The kind is known: Barberà, Massó and Serizawa (1998), Section 4,
after Example 3, assert without proof that it works on every convex set
(`claim.md`, "What was known", with a counterexample for four projects). The
proofs below are for the axes and defaults of the claim.

For three projects the first two properties below are known (`claim.md`, "What
was known"): the proof in Lean does not cite them, and proves them again.

*   **Strategy-proof.** A voter who changes her report cannot move a
    coordinate of the outcome closer to her own (`IsClip.between`). If the
    norm is monotone along the axes, no misreport helps (`Axes.exists_rule`).
*   **The outcome is a division.** If the share of each project depends on at
    most two coordinates, then at every profile either the default or some
    voter has, in both coordinates, a value no better for that project than
    the outcome. So the outcome's share is at least hers, which is not
    negative (`Axes.exists_fairRule`).
*   **Sign proportional.** The same comparison, with a default whose shares
    are positive and which is in a general position to the unit divisions.
*   **Single-minded positive share** follows from sign proportionality for
    every norm (`positiveShare`).

The three cases:

*   **Three projects** (`Three.lean`). The differences of divisions form a
    plane. Take `u`, `v` on the unit sphere with the largest determinant
    relative to their norms: then `||u|| <= ||u + s v||` and
    `||v|| <= ||v + s u||` for all `s`, so the norm is monotone along `u` and
    `v`. The share of a project depends on two coordinates, since there are
    only two. The default gives the project `k` a share proportional to
    `|u_k| + |v_k|`, the incentre of the triangle of divisions for the `l_1`
    distance of the coordinates. `general_position` shows that it works for
    every basis.
*   **Four projects** (`Four.lean`). The axes are `(1, -1, 0, 0)`,
    `(0, 0, 1, -1)` and `(1, 1, -1, -1)`, and the default is uniform. The
    norm does not change when the first two coordinates are swapped, or the
    last two, so it is even, hence monotone, along each axis. At a
    single-minded profile the outcome is `e_k` if all voters support `k`,
    half and half if the supported projects are exactly the first two or
    exactly the last two, and uniform otherwise. (This sentence is a hand
    computation; the theorem states sign proportionality.)
*   **`l_2` and any `m`** (`Euclid.lean`). The coordinate `k` is
    `k p_k - (p_0 + ... + p_{k-1})`. These axes are orthogonal
    (`sum_sq_eq`). The outcome takes the smallest report in each coordinate:
    the default is the first unit division, where every coordinate is least.
    Going down from the last project, the total share of the first `k`
    projects is at least that of every voter, so every share is nonnegative
    (`exists_division`).

## Cases that could have killed the claim

*   `n = 1`: unanimity forces the outcome to be the report, and the rule gives
    it.
*   [BXL27], Theorem 1, and the sealed result on `l_2`, `m >= 4`, `n >= 3`
    (`efficient_strategyproof_dictatorship_proof`) say that strategy-proof and
    Pareto efficient mechanisms are unfair or dictatorships. No conflict: the
    rules here are not efficient.
*   `proportional_unanimous_l2_refutation`: its proof shows that there is no
    strategy-proof, unanimous and proportional mechanism for `l_2`, `n = 2`,
    `m = 3`. No conflict: sign proportionality is weaker.

## What was tried for five projects (L5, no claim)

A floating-point search over coordinate-wise medians of two reports and one
default in orthonormal bases, with the `l_2` norm, found bases that stay in the
simplex and are sign proportional for `m = 3` and `m = 4`, and none for
`m = 5`: the best one that local searches found in 400 seconds left the simplex by
`0.004` on the sampled profiles. This is no evidence about other
kinds of mechanisms.
