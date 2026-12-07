# Q6: an upper bound below the published one: 11/5

This result solves the challenge `affine_congestion@paving_matroid_symmetric` of the question Q6, `paving_matroid_symmetric`: an upper bound below the published one: 11/5.

*   **Statement.** `Stmt_solution` in `lean/LoopGT/Domains/AffineCongestion/Claims/PavingMatroidSymmetricUpper11Over5.lean`.
*   **Challenge.** `lean/LoopGT/Domains/AffineCongestion/Challenges/PavingMatroidSymmetric.lean` and `domains/affine_congestion/challenges/paving_matroid_symmetric.json`.
*   **Baseline.** B. Hao and C. Michini, Price of Anarchy in Paving Matroid Congestion Games, ACM Transactions on Economics and Computation 14(3), pp. 1-25, 2026, Theorem 1.3 and its proof in Section 5 (the PoA of symmetric paving matroid congestion games with affine delays is at most 17/7; numbering of the manuscript submitted to the journal, https://optimization-online.org/wp-content/uploads/2023/11/TEAC_Matroid.pdf; conference version SAGT 2024, LNCS 15156, pp. 353-370, https://doi.org/10.1007/978-3-031-71033-9_20), https://doi.org/10.1145/3787968
*   **Proof.** `solution` in `lean/LoopGT/Domains/AffineCongestion/Claims/PavingMatroidSymmetricUpper11Over5/Proof.lean`, which the audit checks.

`python -m loopgt new-solution` wrote this file, and the gate checks it against what it writes.
