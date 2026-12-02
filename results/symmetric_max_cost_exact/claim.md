# Claim: exact max-cost price of anarchy of symmetric affine congestion games

Model: the sealed Setup of `affine_congestion` (Christodoulou and Koutsoupias,
STOC 2005, Section 2, [CK05]): atomic unweighted congestion games, `N >= 1`
players, finitely many facilities, a pure strategy is a set of facilities,
every player has at least one strategy, facility `e` used by `k` players costs
`a_e k + b_e` with `a_e, b_e >= 0`. A game is symmetric when all players have
the same strategy set. Pure Nash equilibria (weak inequality), social cost
`Max(A)`, the largest player cost. No other hypothesis is used.

## Statement

For symmetric games with exactly `N` players, the pure price of anarchy of the
maximum social cost is

*   `(5N + 1)/(2N + 2)` for every `N >= 3`;
*   `5/3` for `N = 2`;
*   `1` for `N = 1`.

Precisely (`Stmt_symmetricMaxCostExact` in
`lean/LoopGT/Domains/AffineCongestion/Claims/SymmetricMaxCostExact.lean`):

1.  Valid symmetric games exist, and every pure Nash equilibrium `A` and every
    pure strategy profile `P` of a valid symmetric game with `n` players
    satisfy `Max(A) <= (5n + 1)/(2n + 2) * Max(P)`. Stated as
    `LowersUpperBound family IsSymmetric symMaxExceeds 1 5`, where
    `symMaxExceeds G r` says that `G` has an equilibrium above
    `(5n + r)/(2n + 2)` times some profile; `r = 5` is the bound `5/2` of
    [CK05], Theorem 7.
2.  For every `N >= 3` and every `b < (5N + 1)/(2N + 2)`, some valid
    symmetric game with `N` players has an equilibrium `A` and a profile `P`
    with `Max(A) > b * Max(P)` (`ExceedsInLimit`). This is [CK05], Theorem 8,
    already proved in the sealed calibration (`symmetricMaxLowerBound`); it is
    restated so that the claim gives the exact value.
3.  For `N = 2` (`ExactValue 2 (5/3)`): such games exist; no valid symmetric
    two-player game has `Max(A) > 5/3 * Max(P)`, and `5/3 < 5/2`; every value
    below `5/3` is exceeded, by one game whose ratio is exactly `5/3`.
4.  For `N = 1` (`ExactValue 1 1`): likewise with the value `1`.

The values are attained: for `N >= 3` by the construction of [CK05],
Theorem 8; for `N = 2` by the game below; for `N = 1` by any one-player game
with positive cost.

## Baseline

*   Upper bound `5/2` for every `N`: [CK05], Theorem 7 (Theorem 6 of the
    authors' version). It is the strongest published upper bound we found.
*   Lower bound `(5N + 1)/(2N + 2)`: [CK05], Theorem 8, whose construction
    needs `N >= 3`. For `N = 2` the only published lower bound we found is
    `(5N - 2)/(2N + 1) = 8/5`, from the authors' version, Theorem 3, which it
    states "for both the maximum and the average social cost".
*   [CK05], Table 1, lists the symmetric max-cost case as the open range
    `(5N + 1)/(2N + 2)` to `5/2`. The authors' version says after its
    Theorem 6: "In fact, the exact price of anarchy is (5N + 1)/(2N + 2),
    something less than 5/2, but we leave the details for the full version of
    this work." We found no full version and no proof of the remark
    elsewhere. The claim proves it for `N >= 3` and shows that it is false for
    `N = 1` (value `1`, not `3/2`) and `N = 2` (value `5/3`, not `11/6`).

So the claim improves the upper bound `5/2` to the exact value at every `N`,
and the lower bound at `N = 2` from `8/5` to `5/3`.

## The upper bound, in short

Fix player `i` and write `x_e`, `y_e` for the loads of `e` at `A` and `P`,
`z_e = 1` if `e` is in `A_i`. Because the game is symmetric, player `i` may
switch to every `P_j`; facilities it already uses keep their load. Summing
over `j`:

(I) `N c_i(A) <= sum_e y_e (a_e (x_e + 1) + b_e) - sum_e a_e y_e z_e`.

Every player switching to every `P_j` gives, as in the proof of [CK05],
Theorem 3:

(II) `N Sum(A) <= sum_e y_e (N a_e (x_e + 1) + N b_e) - sum_e a_e x_e y_e`.

With `D = 2N(N + 1)`, `(2N + 1)` times the slack of (I) plus the slack of
(II) plus `(5N + 1) Sum(P)` is at least `D c_i(A)`, facility by facility. Per
facility this is, for the slope `a_e`:

*   `z = 0`: `-N x^2 + 3N x y - (5N + 1) y^2 + (3N + 1) y <= 0`,
*   `z = 1` (so `x >= 1`): `N x - N x^2 + 3N x y + N y - (5N + 1) y^2 <= 0`,

for all nonnegative integers `x`, `y` (at `y = 1` the first is
`-N (x - 1)(x - 2) <= 0`, the second `-N (x - 2)^2 - 1 <= 0`); and for the
intercept `b_e`, `N (z - x) - 2N y <= 0`. Hence
`2N(N + 1) c_i(A) <= (5N + 1) Sum(P) <= (5N + 1) N Max(P)`. For `N = 2` the
multipliers `6, 2, 1, 5` give `6 c_i(A) <= 5 Sum(P)`, so `5/3`. For `N = 1`
the switch to `P_1` is the profile `P` itself. [CK05]'s proof of Theorem 7 drops the term
`-sum a_e y_e z_e` of (I) and uses Theorem 1 in place of (II); with (II)
alone it would give `(5N + 1)/(2N + 1)`, and the term `-sum a_e y_e z_e`
closes the rest of the gap.

## The game for `N = 2`

Five facilities with `b_e = 0` and slopes `3, 1, 2, 1, 2`; both players have
the strategies `A1 = {0, 1, 3}`, `A2 = {2, 4}`, `P1 = {1, 2}`,
`P2 = {3, 4}`. At `A = (A1, A2)` every load is 1 and the costs are 5 and 4;
switches cost 8, 5, 5 for player 1 and 10, 4, 4 for player 2, so `A` is a
pure Nash equilibrium. At `P = (P1, P2)` both costs are 3. Ratio `5/3`.

## Not covered

Mixed or correlated equilibria, polynomial latencies, and asymmetric games
(where the value is `Theta(sqrt N)`, [CK05], Theorems 5 and 6) are outside
the claim. The sum social cost is not concerned.
