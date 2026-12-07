# Q6: a lower bound above the published one: 158/107

This result solves the challenge `affine_congestion@paving_matroid_symmetric` of the question Q6, `paving_matroid_symmetric`: a lower bound above the published one: 158/107.

*   **Statement.** `Stmt_solution` in `lean/LoopGT/Domains/AffineCongestion/Claims/PavingMatroidSymmetricLower158Over107.lean`.
*   **Challenge.** `lean/LoopGT/Domains/AffineCongestion/Challenges/PavingMatroidSymmetric.lean` and `domains/affine_congestion/challenges/paving_matroid_symmetric.json`.
*   **Baseline.** B. Hao and C. Michini, Price of Anarchy in Paving Matroid Congestion Games, ACM Transactions on Economics and Computation 14(3), pp. 1-25, 2026, Theorem 1.1 and its proof in Section 4 (the worst-case PoA of symmetric paving matroid congestion games with affine delays is at least 13/9, by an instance with N = 6 players whose PNE costs 26 and whose optimum costs 18; numbering of the manuscript submitted to the journal, https://optimization-online.org/wp-content/uploads/2023/11/TEAC_Matroid.pdf; conference version SAGT 2024, LNCS 15156, pp. 353-370, https://doi.org/10.1007/978-3-031-71033-9_20), https://doi.org/10.1145/3787968
*   **Proof.** `solution` in `lean/LoopGT/Domains/AffineCongestion/Claims/PavingMatroidSymmetricLower158Over107/Proof.lean`, which the audit checks.

`python -m loopgt new-solution` wrote this file, and the gate checks it against what it writes.
