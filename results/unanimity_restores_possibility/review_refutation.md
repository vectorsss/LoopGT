# Refutation attempt: unanimity_restores_possibility

No counterexample was found. All four parts survived the exact tests below.
For each part I also worked out a hand argument that it is true. No machine
checked these arguments, so they are evidence, not proofs.

## Reading

All objects are those of the domain's Setup: `E.Valid` (`n >= 1`, `m >= 1`, a
norm on the span of the differences of divisions), and a mechanism is any
function from profiles to divisions that may depend on `n`, `m` and the norm.
*Fair* means strategy-proof, unanimous, anonymous, sign proportional and SMPS.

1.  For all `E` with `m = 3`, any `n >= 1` and any norm, some mechanism is fair.
2.  For all `E` with `m = 4`, any `n >= 1` and any norm that every permutation
    of the coordinates preserves, some mechanism is fair.
3.  For every real `p >= 1` and `n >= 1`, part 2 holds for `m = 4` and `l_p`.
4.  For `l_2` and all `n, m >= 1`, some mechanism is strategy-proof, unanimous
    and anonymous.

The claim also says that each part has environments, including `m = 3` with a
strictly convex norm and `n >= 2`, and `l_2` with `m >= 5` and `n >= 2`.

I found no second reading of parts 1 to 4 that changes their truth. I also
tested these statements of `claim.md` outside the four parts:

*   "SMPS follows from sign proportionality";
*   the `m = 4` example with a negative share;
*   the descriptions of the mechanisms under "Limits".

## Instances that satisfy the hypotheses

*   Parts 1 and 2, smallest: `n = 1`, any norm; `A(P) = P_1` is fair.
*   Part 1, not trivial: `n = 2`, `m = 3`, `l_2` (strictly convex). Take the
    orthogonal axes `(1,-1,0)` and `(1,1,-2)`, and as outcome the
    coordinate-wise median of the two reports and the default
    `(1/6, 1/2, 1/3)`. At single-minded profiles (projects numbered from 0):
    `A(e0,e1) = (1/3, 2/3, 0)`, `A(e0,e2) = (1/3, 1/3, 1/3)`,
    `A(e1,e2) = (1/6, 1/2, 1/3)`.
*   Parts 2 and 3: `n = 2`, `m = 4`, `l_1`, `l_2` or `l_infinity`; axes
    `(1,1,-1,-1)`, `(1,-1,0,0)`, `(0,0,1,-1)`, default `(1/4,1/4,1/4,1/4)`.
    `A(e0,e1) = (1/2,1/2,0,0)`, `A(e2,e3) = (0,0,1/2,1/2)`, and any other two
    different vertices give the default.
*   Part 4: `n = 2`, `m = 5`, `l_2`; the coordinate-wise minimum in the
    coordinates `k p_k - (p_0 + ... + p_(k-1))`.

## Attempts

All computations use `fractions.Fraction`, with no floating point and the
standard library only. Seed 20261211, Python 3.14.3, 39 s. To reproduce, from
the repository root:

```
python3 -B runs/20261211T150751Z-explorer-claude-code-f015/scripts/refute.py
python3 -B runs/20261211T150751Z-explorer-claude-code-f015/scripts/instance.py
```

An existence claim is refuted by an impossibility, or, for one construction,
by a profile where it fails. I built the mechanisms that `claim.md` describes
and searched for such a profile. A "test" below is one profile, voter, misreport
and norm: it checks that the outcome is a division and that the misreport does
not help. Each set takes all pairs of reports and all misreports on a grid for
`n = 2`, which includes the vertices and ties, and random profiles with
`n <= 5` and many zero shares. Unanimity was checked for `n <= 4` at the grid
points, and anonymity on the random profiles.

| Part | What was varied | Tests | Violations |
|---|---|---|---|
| 1 | polygonal norms (random, not symmetric, not strictly convex) | 75,400 | 0 |
| 1 | 40 norms `sqrt(a x^2 + 2b xy + c y^2)`, `l_2` among them | 52,000 | 0 |
| 1 | default exists: all 752 pairs of axes with integer entries in `[-4, 4]` | 752 | 0 |
| 2, 3 | 10 symmetric norms: `l_1` to `l_4`, `l_infinity`, Ky Fan 2 and 3, range, two mixed | 468,750 | 0 |
| 4 | `l_2`, `m = 1, ..., 8` | 199,338 | 0 |

*   **Single-minded profiles.** All of them for `n <= 4` were checked for sign
    proportionality and SMPS in parts 1 and 2.
*   **Degenerate cases.** `n = 1`, `m = 1` and `m = 2` in part 4, equal
    reports, axes parallel to an edge of the triangle, and norms that are not
    strictly convex: no failure.
*   **A false alarm in part 1.** For the skewed axes `(2,3)` and `(3,4)`
    (first two coordinates of sum-zero vectors), no default with denominator
    up to 12 works. An exact search over the cells of the arrangement found
    one: `(29/105, 41/105, 1/3)`. So the default cannot be taken from a coarse
    grid, but it exists.

Hand arguments, by the place where each part could have failed:

*   **Part 1, the default.** Every normed plane has a basis of mutually
    Birkhoff-James orthogonal vectors, along which the norm is
    orthant-monotonic, so medians are strategy-proof. The outcome is in the hull
    of the reports and the default. Sign proportionality fails for support
    `{i, j}` only if clamping the default `a` to the box of `e_i`, `e_j` gives
    a vertex. For interior `a` that happens only if a vertex lies between the
    two others in both coordinates, or if two vertices agree in one coordinate.
    In either case some interior points near the opposite or the shared edge
    avoid it.
*   **Part 2, the sign flips.** Swapping projects 0 and 1 flips the second
    axis, swapping 2 and 3 flips the third, and swapping the pairs, with `-v`,
    flips the first. So the norm is orthant-monotonic. With coordinates
    `(x, y, z)` around the default, a division is `|y| <= 1/4 + x` and
    `|z| <= 1/4 - x`. The outcome satisfies both, in each case of the sign of
    the outcome's `x`.
*   **Part 4, feasibility.** Every division has coordinates at least `-1`,
    those of the default `e_0`, so the rule is the coordinate-wise minimum.
    With `S_k = p_0 + ... + p_k`, `p_k = (S_k + x_k)/(k+1)`, and by induction
    from `k = m - 1` the outcome's `S_k` is at least that of every report. So
    `p_k` is at least that of the voter with the smallest `x_k`, hence `>= 0`.
*   **SMPS from sign proportionality.** If `q_j > 0`, then
    `||e_j - q|| = (1 - q_j) ||e_j - q'||` for some `q'` with `q'_j = 0`, or
    `q = e_j`. Either way `q` is not worst, for any norm and `m >= 2`.

Statements of `claim.md` outside the four parts:

*   The example `(-1/36, 23/36, 5/36, 1/4)` is right. With a box of half-width
    `1/100` or `1/1000` around the uniform division, in these coordinates, the
    first share is negative wherever the outcome lies on the third axis.
*   "Limits", part 2 (outcome at single-minded profiles): right on all 1,364
    profiles with `n <= 5`.
*   "Limits", part 4 (outcome with two or more supported projects): right on
    all 10,164 such profiles with `m <= 8`, `n <= 4`.
*   The theorem and corollaries of [BXL27] cited under "Baseline" agree with
    the domain's calibration statements.

Not tested: what the claim says of other papers, and that the proof of
`proportional_unanimous_l2_refutation` covers `n = 2`, `m = 3`. No checker of
the domain fits these instances, so there is no certificate.

## Counterexample

none found

HYPOTHESES: satisfied
REFUTATION: none
