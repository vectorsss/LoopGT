# Q18: an upper bound below the published one: 1/25

This result solves the challenge `maximin_share@mms_three_agents_goods` of the question Q18, `mms_three_agents_goods`: an upper bound below the published one: 1/25.

*   **Statement.** `Stmt_solution` in `lean/LoopGT/Domains/MaximinShare/Claims/MmsThreeAgentsGoodsUpper1Over25.lean`.
*   **Challenge.** `lean/LoopGT/Domains/MaximinShare/Challenges/MmsThreeAgentsGoods.lean` and `domains/maximin_share/challenges/mms_three_agents_goods.json`.
*   **Baseline.** U. Feige and A. Norkin, Improved maximin fair allocation of indivisible items to three agents, arXiv preprint, 2022, Theorem 12 (every instance with three agents and goods has an 11/12-MMS allocation, so the gap 1 - r is at most 1/12; computer assisted), https://arxiv.org/abs/2205.05363v1
*   **Proof.** `solution` in `lean/LoopGT/Domains/MaximinShare/Claims/MmsThreeAgentsGoodsUpper1Over25/Proof.lean`, which the audit checks.

`python -m loopgt new-solution` wrote this file, and the gate checks it against what it writes.
