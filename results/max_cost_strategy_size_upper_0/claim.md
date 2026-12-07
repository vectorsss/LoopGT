# Q3: an upper bound below the published one: 0

This result solves the challenge `affine_congestion@max_cost_strategy_size` of the question Q3, `max_cost_strategy_size`: an upper bound below the published one: 0.

*   **Statement.** `Stmt_solution` in `lean/LoopGT/Domains/AffineCongestion/Claims/MaxCostStrategySizeUpper0.lean`.
*   **Challenge.** `lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostStrategySize.lean` and `domains/affine_congestion/challenges/max_cost_strategy_size.json`.
*   **Baseline.** G. Christodoulou and E. Koutsoupias, The price of anarchy of finite congestion games, Proceedings of the 37th Annual ACM Symposium on Theory of Computing (STOC 2005), pp. 67-73, 2005, Theorem 5 and the last line of its proof (Max(A) <= (1 + sqrt(5N/2)) Max(P) for strategies of any size, so the exponent of N is at most 1/2; Theorem 4 of the authors' version, https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf), https://doi.org/10.1145/1060590.1060600
*   **Proof.** `solution` in `lean/LoopGT/Domains/AffineCongestion/Claims/MaxCostStrategySizeUpper0/Proof.lean`, which the audit checks.

`python -m loopgt new-solution` wrote this file, and the gate checks it against what it writes.
