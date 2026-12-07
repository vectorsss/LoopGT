# Q13: an upper bound below the published one: 2

This result solves the challenge `affine_congestion@max_cost_series_parallel_symmetric` of the question Q13, `max_cost_series_parallel_symmetric`: an upper bound below the published one: 2.

*   **Statement.** `Stmt_solution` in `lean/LoopGT/Domains/AffineCongestion/Claims/MaxCostSeriesParallelSymmetricUpper2.lean`.
*   **Challenge.** `lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostSeriesParallelSymmetric.lean` and `domains/affine_congestion/challenges/max_cost_series_parallel_symmetric.json`.
*   **Baseline.** G. Christodoulou and E. Koutsoupias, The price of anarchy of finite congestion games, Proceedings of the 37th Annual ACM Symposium on Theory of Computing (STOC 2005), pp. 67-73, 2005, Theorem 7, page 71 (the pure price of anarchy of symmetric linear congestion games for the maximum social cost is at most 5/2, for every number of players, so also for all large N on series-parallel networks; Theorem 6 of the authors' version, https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf), https://doi.org/10.1145/1060590.1060600
*   **Proof.** `solution` in `lean/LoopGT/Domains/AffineCongestion/Claims/MaxCostSeriesParallelSymmetricUpper2/Proof.lean`, which the audit checks.

`python -m loopgt new-solution` wrote this file, and the gate checks it against what it writes.
