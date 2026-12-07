# Q1: an upper bound below the published one: 1

This result solves the challenge `affine_congestion@max_cost_sqrt_constant` of the question Q1, `max_cost_sqrt_constant`: an upper bound below the published one: 1.

*   **Statement.** `Stmt_solution` in `lean/LoopGT/Domains/AffineCongestion/Claims/MaxCostSqrtConstantUpper1.lean`.
*   **Challenge.** `lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostSqrtConstant.lean` and `domains/affine_congestion/challenges/max_cost_sqrt_constant.json`.
*   **Baseline.** G. Christodoulou and E. Koutsoupias, The price of anarchy of finite congestion games, Proceedings of the 37th Annual ACM Symposium on Theory of Computing (STOC 2005), pp. 67-73, 2005, Theorem 5 and the last line of its proof (Max(A) <= (1 + sqrt(5N/2)) Max(P), so c <= sqrt(5/2); Theorem 4 of the authors' full version, https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf), https://doi.org/10.1145/1060590.1060600
*   **Proof.** `solution` in `lean/LoopGT/Domains/AffineCongestion/Claims/MaxCostSqrtConstantUpper1/Proof.lean`, which the audit checks.

`python -m loopgt new-solution` wrote this file, and the gate checks it against what it writes.
