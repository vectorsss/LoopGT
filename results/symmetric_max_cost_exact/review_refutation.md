# Refutation attempt: symmetric_max_cost_exact

Explorer run `runs/20261202T160132Z-explorer-claude-code-afa5/`. I read only
`claim.md`, the Setup and the Statements of `affine_congestion`; not the
claim's Lean files, its evidence or its summary. Tools: Python 3.12.9,
scipy 1.15.1 (HiGHS), numpy 2.1.3, `fractions` for every exact check.
Scripts are in `runs/20261202T160132Z-explorer-claude-code-afa5/scripts/`.

## Reading

The model is `Game` of the Setup under `Valid`: `n >= 1` players, every
player has at least one strategy (a finite set of facilities, possibly
empty), real `a_e, b_e >= 0`, cost `a_e k + b_e` at load `k`. Symmetric: all
players have the same strategy set. Pure Nash equilibrium with weak
inequality. `Max(A) = max_i c_i(A)`. "Value above `r`" means: some pure Nash
equilibrium `A` and some profile `P` with `Max(A) > r * Max(P)`, as in
`maxExceeds`, so a game whose optimum costs 0 exceeds nothing.

I tested these statements, for each number of players `N`:

1.  Upper bound: for every valid symmetric game with `N` players, every pure
    Nash equilibrium `A` and every profile `P`,
    `Max(A) <= v(N) * Max(P)` with `v(1) = 1`, `v(2) = 5/3`,
    `v(N) = (5N + 1)/(2N + 2)` for `N >= 3`. (Item 1 states the weaker bound
    `(5N + 1)/(2N + 2)` for every `N`, which items 3 and 4 strengthen at
    `N = 1, 2`; the strongest reading is the one I tested.)
2.  Sharpness: for every `b < v(N)` some valid symmetric `N`-player game has
    `Max(A) > b * Max(P)`; at `N = 1, 2` (and, as found below, `N <= 7`) by a
    game whose ratio equals `v(N)`.
3.  Existence of valid symmetric games with `N` players (the `Witness`
    conjunct).

The claim is precise enough to test; I found no second reading that changes
the values.

## Instances that satisfy the hypotheses

*   `N = 1`: one facility, `a = 1, b = 0`, strategy set `{{0}}`. Valid,
    symmetric; the only profile is an equilibrium with cost 1; ratio 1.
*   `N = 2`: the game of `claim.md` (slopes `3, 1, 2, 1, 2`, `b = 0`,
    strategies `{0,1,3}, {2,4}, {1,2}, {3,4}`). Checked exactly by full
    enumeration of its 16 profiles (`scripts/brute.py`): `A = ({0,1,3},
    {2,4})` is a pure Nash equilibrium with `Max(A) = 5`, the optimum of
    `Max` is 3, ratio exactly `5/3`.
*   `N = 3..7`: the rational primal optima of the LP below are explicit
    games (one facility per type in the support) with ratio exactly
    `(5N + 1)/(2N + 2)`, checked feasible in exact arithmetic.

HYPOTHESES are satisfied for every `N` tested.

## Attempts

1.  **Exact worst case by LP over facility types**
    (`scripts/type_lp.py`, `python3 scripts/type_lp.py 1 2 3 4 5 6 7`).
    For fixed `N`, label the strategies `A_1..A_N` and `P_1..P_N`; a
    facility type is a nonempty set of labels, facilities of one type merge
    (costs are additive and loads are the same), and the strategy set may be
    taken to be exactly `{A_1..A_N, P_1..P_N}` since more strategies only add
    equilibrium constraints. Variables `a_t, b_t >= 0`; maximize `c_1(A)`
    subject to `c_j(P) <= 1` for all `j` and every Nash constraint
    `c_i(A) <= c_i(A_{-i}, S)`. Its value is the supremum of
    `Max(A)/Max(P)` over symmetric `N`-player games, so it tests the upper
    bound and the sharpness together, with no sampling. The float optimum
    was rationalized and checked in exact arithmetic both ways: the dual
    vector `y >= 0` satisfies `y^T M >= obj` exactly (exact upper bound), and
    the primal vector satisfies every constraint exactly (exact lower bound).

    | N | types | LP value | exact upper (dual) | exact lower (primal) | claimed |
    |---|---|---|---|---|---|
    | 1 | 3 | 1 | 1 | 1 | 1 |
    | 2 | 15 | 1.6667 | 5/3 | 5/3 | 5/3 |
    | 3 | 63 | 2 | 2 | 2 | 2 |
    | 4 | 255 | 2.1 | 21/10 | 21/10 | 21/10 |
    | 5 | 1023 | 2.1667 | 13/6 | 13/6 | 13/6 |
    | 6 | 4095 | 2.2143 | 31/14 | 31/14 | 31/14 |
    | 7 | 16383 | 2.25 | 9/4 | 9/4 | 9/4 |

    For `N = 1..7` the exact worst case equals the claimed value; in
    particular `11/6` is not reached at `N = 2` and `3/2` not at `N = 1`, as
    the claim says. N = 6 and 7 took 5 min 50 s together.
2.  **Random explicit games, exact enumeration** (`scripts/brute.py`,
    `python3 scripts/brute.py 1 20000`, seed 1): 20000 random symmetric
    games, `N` in 1..4, 1..6 facilities, slopes in 0..4, intercepts in
    {0, 1, 2}, up to 5 strategies; every profile enumerated, every
    equilibrium checked. No ratio above the claimed value; best ratios found
    were 1, 7/6, 9/8, 8/7 for `N = 1..4` (a weak search, kept as a check of
    the LP's modelling, not as evidence of tightness).
3.  **The per-facility inequalities of the proof sketch**
    (`scripts/facility_ineq.py`, `python3 scripts/facility_ineq.py 40 150`):
    the `z = 0`, `z = 1` and intercept inequalities of `claim.md` checked on
    all integers `N <= 40`, `0 <= x, y <= 150`: no violation.

Not covered by my tests: `N >= 8` (the LP has `2^(2N) - 1` types; the upper
bound there rests on the claim's proof, which the audit checks in Lean).

## Counterexample

none found

HYPOTHESES: satisfied
REFUTATION: none
