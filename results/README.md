# Models and results

Generated from the domain packs `domains/<d>/` and the records
`results/<id>/result.json` by `python -m loopgt status --write`.
Do not edit it by hand: `seal-claim` and `auto-setup` regenerate it when
they seal.

## Models

One row per domain pack, by name:

*   **Source**: the source of the model, as `setup_review.md` cites it.
*   **Review level**: who compared the Setup with its source: `human`,
    `agent` (sealed after an agent review only) or `draft` (nobody yet);
    `stale` and a reason if a file that its seal rests on changed since.
*   **Calibration targets proved**: how many of the manifest's targets of
    kind `calibration`, known results of the source, `calibration.md`
    records as proved, out of how many. The audit, which CI runs on every
    pull request, is what certifies a proof.
*   **Findings**: what formalising the source showed about it, written by
    agents and not reviewed by a human; `-` if nothing is recorded.

| Domain | Source | Review level | Calibration targets proved | Findings |
|---|---|---|---|---|
| affine_congestion | G. Christodoulou and E. Koutsoupias, \*The price of anarchy of finite congestion games\*, Proceedings of the 37th Annual ACM Symposium on Theory of Computing (STOC 2005), pages 67-73, https://doi.org/10.1145/1060590.1060600, cited below as \[CK05\]. Read in full from the proceedings version (six pages) | human | [8 / 8](../domains/affine_congestion/calibration.md) | [findings.md](../domains/affine_congestion/findings.md) |
| algorithmic_collusion | Á. Cartea, P. Chang, J. Penalva and H. Waldon, \*Algorithmic collusion and a folk theorem from learning with bounded rationality\*, Games and Economic Behavior 157 (2026) 1–21, https://doi.org/10.1016/j.geb.2025.11.012, cited below as \[CCPW26\] | agent | [12 / 12](../domains/algorithmic_collusion/calibration.md) | [findings.md](../domains/algorithmic_collusion/findings.md) |
| budget_aggregation | X. Bai, G. Xu and W. Li, \*Strategy-proofness, Pareto efficiency, and sign proportionality in budget aggregation with strictly convex norm-induced preferences: An impossibility result\*, Games and Economic Behavior 162 (2027) 104086, https://doi.org/10.1016/j.geb.2026.104086, cited below as \[BXL27\] | agent | [15 / 15](../domains/budget_aggregation/calibration.md) | [findings.md](../domains/budget_aggregation/findings.md) |
| demo_nfg | textbook definitions (no paper) | draft | [2 / 2](../domains/demo_nfg/calibration.md) | - |
| maximin_share | the owner's statement of the question \`mms\_three\_agents\_goods\`, "The maximin share guarantee for three agents with goods", cited below as \[S\] and quoted in full in the next section. It is not a paper. Its definitions hold where the literature differs. The literature, for calibration alone: | agent | [7 / 7](../domains/maximin_share/calibration.md) | [findings.md](../domains/maximin_share/findings.md) |
| pollution_shapley | L. Petrosjan and G. Zaccour, \*Time-consistent Shapley value allocation of pollution cost reduction\*, Journal of Economic Dynamics & Control 27 (2003) 381-398, https://doi.org/10.1016/S0165-1889(01)00053-7, cited below as \[PZ03\]. Read in full from the published version (18 pages) | human | [8 / 8](../domains/pollution_shapley/calibration.md) | [findings.md](../domains/pollution_shapley/findings.md) |

## Results

One row per result, graded `SUBSTANTIVE` first, then `INCREMENTAL`, `KNOWN`
and ungraded, by id within a grade. The id links to the result's summary.
[docs/review_modes.md](../docs/review_modes.md) explains the columns:

*   **Status**: `candidate` (not verified), `evidence` (a numerical
    observation, not a theorem), `verified` (approved by the Reviewer,
    sealed or frozen, and confirmed by the non-LLM verifier), `approved`
    (verified and graded `SUBSTANTIVE`), `accepted` (approved, on a
    human-reviewed specification, and signed off by a human) or
    `rejected`.
*   **Grade**: the Reviewer's grade of significance, `SUBSTANTIVE`,
    `INCREMENTAL` or `KNOWN`; `-` before the first review.
*   **Review level**: who compared the specification, the Setup and the
    claim, with its source: `human`, `agent` (sealed after an agent review
    only) or `draft` (nobody yet); `stale` and a reason if a file that a
    seal of it rests on changed since, which counts as `draft`.
*   **Trust**: the trust level, `L1` to `L5`
    ([docs/trust_levels.md](../docs/trust_levels.md)).

| Result | Domain | Class | Status | Grade | Review level | Trust | Claim |
|---|---|---|---|---|---|---|---|
| [shapley_side_payments](shapley_side_payments/summary.md) | pollution_shapley | property | approved | SUBSTANTIVE | agent | L1 | In every valid game of the Petrosjan-Zaccour (2003) model, at the constant feedback Nash equilibrium, the Shapley value of player i in every subgame is its own cost under the cooperative emissions plus a constant side payment tau\_i = gamma a^2/rho (D\_n(ebar\_i/a) - mean\_j D\_n(ebar\_j/a)), a = pi/(gamma(rho+delta)), with, for n >= 2, D\_n zero on \[0,1\], strictly decreasing on \[1,n\] and constant on \[n,inf) (for n = 1, tau = 0); the IDP is the player's instantaneous cooperative cost plus rho tau\_i; players with larger ebar never pay more; no payment is needed iff all ebar\_i \<= a, or all ebar\_i >= n a, or all ebar\_i are equal; the IDP is nonnegative for n \<= 4 and can be negative at t = 0 for every n >= 5. |
| [markov_potential_characterisation](markov_potential_characterisation/summary.md) | algorithmic_collusion | property | verified | INCREMENTAL | agent | L1 | Among valid instances whose stage game is an exact potential game, G^inf\_m(0) is a Markov potential game (Definition 2 of Cartea, Chang, Penalva and Waldon 2026) if and only if m = 0, or delta = 0, or the stage game has identical interests up to a constant for each player; so the Prisoners' dilemma of their Appendix B with delta in (0, 1) and m >= 1 is one only for g = -1/2, which refutes their Lemma 1 for every g > 0. |
| [minimax_shapley_shift](minimax_shapley_shift/summary.md) | pollution_shapley | property | verified | INCREMENTAL | agent | L1 | In every valid game of the Petrosjan-Zaccour (2003) model, the Shapley value built on the von Neumann-Morgenstern characteristic function equals the one built on the constant feedback Nash equilibrium plus the constant pi/(2 rho (rho+delta)) (sum\_j m\_j - n m\_i), m\_j = min(ebar\_j, pi/(gamma(rho+delta))); the IDPs differ by rho times it, and the two Shapley values agree iff every ebar\_i >= pi/(gamma(rho+delta)) or all ebar\_i are equal. |
| [price_of_anarchy](price_of_anarchy/summary.md) | pollution_shapley | bound | verified | INCREMENTAL | agent | L1 | In every valid n-player game of the Petrosjan-Zaccour (2003) model and every subgame, the total cost at the feedback Nash equilibrium in strategies constant in the stock (unique in that class; stock-dependent feedback equilibria are not covered) is at most n^2/(2n-1) times the grand coalition's minimal cost, attained for every n (ebar\_i = (2-1/n) pi/(gamma(rho+delta)), S = 0), so the price of anarchy is unbounded over the family; under the interior condition the sharp bound is (2n^2-2n+1)/n^2 \< 2. |
| [prisoners_dilemma_mixed_learnable](prisoners_dilemma_mixed_learnable/summary.md) | algorithmic_collusion | property | verified | INCREMENTAL | agent | L1 | In the repeated Prisoners' dilemma of Cartea, Chang, Penalva and Waldon (2026), Appendix B, with recall 1, gain g > 0 and delta in \[0, 1) with 4g(1-delta) \< delta(1+g(1-delta)), so for every g > 0 once delta is close to 1, the profile that plays C after CC, D after DC and DD and suitable mixed actions after CD is a regular subgame perfect equilibrium that is not pure; for small tau the learning dynamics (SBRD) have rest points near it, and all rest points near it are linearly stable. |
| [pure_equilibria_sbrd_stable](pure_equilibria_sbrd_stable/summary.md) | algorithmic_collusion | property | verified | INCREMENTAL | agent | L1 | In every repeated game of Cartea, Chang, Penalva and Waldon (2026), with any recall m and any delta in \[0, 1), no potential function and no regularity of the whole game assumed, every regular pure equilibrium theta of the unperturbed game has a ball around it, of a radius that does not depend on tau, in which for all small tau > 0 the learning dynamics (SBRD) have exactly one rest point; it is linearly stable, attracts every solution that starts in the ball exponentially fast, and tends to theta as tau tends to 0. A pure profile is a regular equilibrium if and only if it is strict. The hypothesis is strictly weaker than that of the source's Theorem 3, and in its Prisoners' dilemma with recall 1 and delta > g/(1+g) it holds for Nash reversion while the game is not regular. Nothing is claimed about the stochastic process (SFP). |
| [symmetric_max_cost_exact](symmetric_max_cost_exact/summary.md) | affine_congestion | bound | verified | INCREMENTAL | agent | L1 | For symmetric congestion games with affine latencies and N players, the pure price of anarchy of the maximum social cost is exactly (5N+1)/(2N+2) for every N >= 3, 5/3 for N = 2 and 1 for N = 1; the upper bound improves 5/2 of Christodoulou and Koutsoupias (STOC 2005), Theorem 7. |
| [unanimity_restores_possibility](unanimity_restores_possibility/summary.md) | budget_aggregation | property | verified | INCREMENTAL | agent | L1 | Strategy-proof, unanimous, anonymous and sign proportional budget mechanisms with single-minded positive share exist for three projects and every norm, and for four projects and every norm that treats the projects alike, such as every l\_p norm with p >= 1; with the l\_2 norm, strategy-proof, unanimous and anonymous ones exist for every number of projects. |
| [affine_series_parallel_symmetric_lower_287_over_200](affine_series_parallel_symmetric_lower_287_over_200/summary.md) | affine_congestion | bound | verified | - | agent | L1 | Solves the challenge affine\_congestion@affine\_series\_parallel\_symmetric of Q4: a lower bound above the published one: 287/200. |
| [efficient_strategyproof_dictatorship_proof](efficient_strategyproof_dictatorship_proof/summary.md) | budget_aggregation | property | verified | - | agent | L1 | Solves the challenge budget\_aggregation@efficient\_strategyproof\_dictatorship of Q19: a proof of the conjecture. |
| [every_norm_proportional_proof](every_norm_proportional_proof/summary.md) | budget_aggregation | property | verified | - | agent | L1 | Solves the challenge budget\_aggregation@every\_norm\_proportional of Q22: a proof of the conjecture. |
| [graphic_matroid_symmetric_n_players_proof](graphic_matroid_symmetric_n_players_proof/summary.md) | affine_congestion | property | verified | - | agent | L1 | Solves the challenge affine\_congestion@graphic\_matroid\_symmetric\_n\_players of Q5: a proof of the conjecture. |
| [irrational_behavior_proof_proof](irrational_behavior_proof_proof/summary.md) | pollution_shapley | property | verified | - | agent | L1 | Solves the challenge pollution\_shapley@irrational\_behavior\_proof of Q9: a proof of the conjecture. |
| [k_uniform_symmetric_upper_1072741752_over_793515661](k_uniform_symmetric_upper_1072741752_over_793515661/summary.md) | affine_congestion | bound | verified | - | agent | L1 | Solves the challenge affine\_congestion@k\_uniform\_symmetric of Q7: an upper bound below the published one: 1072741752/793515661. |
| [k_uniform_symmetric_upper_2000_over_1469](k_uniform_symmetric_upper_2000_over_1469/summary.md) | affine_congestion | bound | verified | - | agent | L1 | Solves the challenge affine\_congestion@k\_uniform\_symmetric of Q7: an upper bound below the published one: 2000/1469. |
| [k_uniform_symmetric_upper_250_over_179](k_uniform_symmetric_upper_250_over_179/summary.md) | affine_congestion | bound | verified | - | agent | L1 | Solves the challenge affine\_congestion@k\_uniform\_symmetric of Q7: an upper bound below the published one: 250/179. |
| [max_cost_series_parallel_symmetric_lower_57453_over_40000](max_cost_series_parallel_symmetric_lower_57453_over_40000/summary.md) | affine_congestion | bound | verified | - | agent | L1 | Solves the challenge affine\_congestion@max\_cost\_series\_parallel\_symmetric of Q13: a lower bound above the published one: 57453/40000. |
| [max_cost_series_parallel_symmetric_upper_2](max_cost_series_parallel_symmetric_upper_2/summary.md) | affine_congestion | bound | verified | - | agent | L1 | Solves the challenge affine\_congestion@max\_cost\_series\_parallel\_symmetric of Q13: an upper bound below the published one: 2. |
| [max_cost_sqrt_constant_upper_1](max_cost_sqrt_constant_upper_1/summary.md) | affine_congestion | bound | verified | - | agent | L1 | Solves the challenge affine\_congestion@max\_cost\_sqrt\_constant of Q1: an upper bound below the published one: 1. |
| [max_cost_strategy_size_upper_0](max_cost_strategy_size_upper_0/summary.md) | affine_congestion | bound | verified | - | agent | L1 | Solves the challenge affine\_congestion@max\_cost\_strategy\_size of Q3: an upper bound below the published one: 0. |
| [minimax_characteristic_function_proof](minimax_characteristic_function_proof/summary.md) | pollution_shapley | property | verified | - | agent | L1 | Solves the challenge pollution\_shapley@minimax\_characteristic\_function of Q11: a proof of the conjecture. |
| [mixed_equilibria_unstable_refutation](mixed_equilibria_unstable_refutation/summary.md) | algorithmic_collusion | property | verified | - | agent | L1 | Solves the challenge algorithmic\_collusion@mixed\_equilibria\_unstable of Q34: a refutation of the conjecture. |
| [mms_three_agents_goods_upper_1_over_22](mms_three_agents_goods_upper_1_over_22/summary.md) | maximin_share | bound | verified | - | agent | L1 | Solves the challenge maximin\_share@mms\_three\_agents\_goods of Q18: an upper bound below the published one: 1/22. |
| [mms_three_agents_goods_upper_1_over_25](mms_three_agents_goods_upper_1_over_25/summary.md) | maximin_share | bound | verified | - | agent | L1 | Solves the challenge maximin\_share@mms\_three\_agents\_goods of Q18: an upper bound below the published one: 1/25. |
| [paving_matroid_symmetric_lower_158_over_107](paving_matroid_symmetric_lower_158_over_107/summary.md) | affine_congestion | bound | verified | - | agent | L1 | Solves the challenge affine\_congestion@paving\_matroid\_symmetric of Q6: a lower bound above the published one: 158/107. |
| [paving_matroid_symmetric_upper_11_over_5](paving_matroid_symmetric_upper_11_over_5/summary.md) | affine_congestion | bound | verified | - | agent | L1 | Solves the challenge affine\_congestion@paving\_matroid\_symmetric of Q6: an upper bound below the published one: 11/5. |
| [proportional_unanimous_four_projects_proof](proportional_unanimous_four_projects_proof/summary.md) | budget_aggregation | property | verified | - | agent | L1 | Solves the challenge budget\_aggregation@proportional\_unanimous\_four\_projects of Q32: a proof of the conjecture. |
| [proportional_unanimous_l2_every_size_refutation](proportional_unanimous_l2_every_size_refutation/summary.md) | budget_aggregation | property | verified | - | agent | L1 | Solves the challenge budget\_aggregation@proportional\_unanimous\_l2\_every\_size of Q31: a refutation of the conjecture. |
| [proportional_unanimous_l2_refutation](proportional_unanimous_l2_refutation/summary.md) | budget_aggregation | property | verified | - | agent | L1 | Solves the challenge budget\_aggregation@proportional\_unanimous\_l2 of Q20: a refutation of the conjecture. |
| [sbrd_convergence_repeated_potential_refutation](sbrd_convergence_repeated_potential_refutation/summary.md) | algorithmic_collusion | property | verified | - | agent | L1 | Solves the challenge algorithmic\_collusion@sbrd\_convergence\_repeated\_potential of Q33: a refutation of the conjecture. |
| [stock_dependent_feedback_equilibria_proof](stock_dependent_feedback_equilibria_proof/summary.md) | pollution_shapley | property | verified | - | agent | L1 | Solves the challenge pollution\_shapley@stock\_dependent\_feedback\_equilibria of Q10: a proof of the conjecture. |
