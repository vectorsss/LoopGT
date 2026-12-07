# Q4: a lower bound above the published one: 287/200

This result solves the challenge `affine_congestion@affine_series_parallel_symmetric` of the question Q4, `affine_series_parallel_symmetric`: a lower bound above the published one: 287/200.

*   **Statement.** `Stmt_solution` in `lean/LoopGT/Domains/AffineCongestion/Claims/AffineSeriesParallelSymmetricLower287Over200.lean`.
*   **Challenge.** `lean/LoopGT/Domains/AffineCongestion/Challenges/AffineSeriesParallelSymmetric.lean` and `domains/affine_congestion/challenges/affine_series_parallel_symmetric.json`.
*   **Baseline.** B. Hao and C. Michini, The price of anarchy in series-parallel network congestion games, Mathematical Programming 203, pp. 499-529, 2024, Theorem 2 and its proof in Section 5 (the PoA of symmetric series-parallel network congestion games with affine delays is at least 27/19 - ε, where ε → 0 as N → ∞; numbering of the preprint of 30 September 2021, https://optimization-online.org/wp-content/uploads/2020/11/8108.pdf), https://doi.org/10.1007/s10107-022-01803-w
*   **Proof.** `solution` in `lean/LoopGT/Domains/AffineCongestion/Claims/AffineSeriesParallelSymmetricLower287Over200/Proof.lean`, which the audit checks.

`python -m loopgt new-solution` wrote this file, and the gate checks it against what it writes.
