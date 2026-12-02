# Evidence: symmetric_max_cost_exact

## Lean (trust level L1)

`LoopGT.AffineCongestion.SymmetricMaxCostExact.symmetricMaxCostExact` proves
`Stmt_symmetricMaxCostExact`.

*   `lake build LoopGT.Domains.AffineCongestion.Claims.SymmetricMaxCostExact.Proof`:
    builds, no warnings.
*   `python -m loopgt audit affine_congestion --only LoopGT.AffineCongestion.SymmetricMaxCostExact.symmetricMaxCostExact`:
    `"status": "proved"`, axioms `propext`, `Classical.choice`,
    `Quot.sound`, no literature axioms; the vacuity check passes (the
    statement has `Witness` beside each `LowersUpperBound`).
*   Files: `Claims/SymmetricMaxCostExact/UpperBound.lean` (inequalities (I)
    and (II) of `claim.md`, the per-facility inequalities, the bounds
    `two_mul_cost_le`, `three_mul_cost_le`, `cost_le_of_one`),
    `Examples.lean` (the games for `N = 2` and `N = 1`, costs computed in
    naturals and checked by `decide`), `Proof.lean`. The lower bound for
    `N >= 3` is the sealed calibration theorem `symmetricMaxLowerBound`.

## How the value was found (L5, not part of the claim)

Scripts in the run directory
`runs/20261202T152043Z-researcher-claude-code-db8e/scripts/` (not committed;
floating-point LPs with scipy/HiGHS).

*   `exact.py`: for `N` players, a symmetric game with an equilibrium `A` and
    a profile `P` can be restricted to the strategy set
    `{A_1, ..., A_N, P_1, ..., P_N}` without breaking the equilibrium, and
    facilities with the same membership pattern in these `2N` sets merge into
    one facility with summed coefficients. The worst ratio is then a linear
    program over the `2^(2N) - 1` patterns (maximise `c_1(A)` subject to the
    equilibrium inequalities and `c_j(P) <= 1`). Values: `N = 1`: `1`;
    `N = 2`: `1.66667` (5/3); `N = 3`: `2`; `N = 4`: `2.1`; `N = 5`: `2.16667`
    (13/6), equal to `(5N + 1)/(2N + 2)` for `N = 3, 4, 5`.
*   `lp2.py`: an LP over facility types `(x, y, z)` with only the
    inequalities (I) and (II); its dual gave the multipliers
    `(2N + 1)/(2N(N + 1))`, `1/(2N(N + 1))`, `(5N + 1)/(2N(N + 1))` for
    `N = 3..6`, which the proof uses for every `N`. Without the term
    `-sum a_e y_e z_e` the same LP gives `(5N + 1)/(2N + 1)`.
*   `n2.py`: the extremal two-player game, rescaled to integer slopes.
