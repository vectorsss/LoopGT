# Blind review of `shapley_side_payments`

This review judges the files in this work tree independently. The independent search is recorded in `review_literature.md`, written before reading the evidence and proofs. I did not consult earlier reviews, other runs, notes, history, pull requests or the domain frontier. References to earlier reviewers in the submitted prose are not evidence for my conclusions.

## Reading of the formal statement

The following is my reading from the Lean definitions and statement.

The family consists of games with a positive natural number of players; strictly positive discount, decay, quadratic abatement coefficient and common linear damage coefficient; nonnegative individual emission capacities; and nonnegative initial stock. Emission profiles are measurable functions of real time satisfying their capacity bounds at every time. Costs are discounted integrals of quadratic abatement costs plus linear stock damage. Stock follows the variation-of-constants solution of the stated linear accumulation equation.

`IsConstantFNE` concerns strategies constant in the stock, tested against admissible individual open-loop deviations in subgames with nonnegative stock and time. The characteristic function fixes outsiders at that equilibrium, minimizes the coalition's total cost, and uses the Nash singleton costs. `shapley` is its weighted marginal-contribution allocation. A cooperative optimum is an admissible minimizer of the grand coalition's total cost. The IDP is the discount rate times the Shapley value along the cooperative stock, minus its derivative within the nonnegative time interval; at zero this is the right derivative.

Write `a = π/(γ(ρ+δ))`, `x_i = ē_i/a`, `g(x,k) = x²/2 − max(x−k,0)²/2`, and `D_n(x) = (Σ_{k=1}^{n−1} g(x,k))/(n−1) − (n/2)max(x−1,0) − min(x,n)²/2`. Then `τ_i = γ a²/ρ (D_n(x_i) − mean_j D_n(x_j))`. For one player Lean's division-by-zero convention defines `D_1`, but subtracting the mean makes `τ_1 = 0`. The statement does not assert the three-piece shape of `D_1`. `Holds` quantifies over all valid games satisfying its condition; `Witness` supplies a valid game satisfying its condition.

The statement asserts all of the following:

1. A valid game with a nonzero transfer exists, and a valid game exists.
2. In every valid game a constant feedback Nash equilibrium exists and the transfers sum to zero. For every such equilibrium, every pair of real numbers `S,t`, every cooperative optimum in that subgame and every player, the Shapley value equals that player's own integrated cooperative cost plus `τ_i`. This clause does not restrict `S,t` to be nonnegative.
3. For every such equilibrium, every cooperative optimum starting from the game's initial stock at time zero, every player and every nonnegative time, the IDP equals the cost of the canonical constant emission `max(0, ē_i−na)`, plus the damage from the cooperative stock, plus `ρτ_i`.
4. Capacity order reverses transfer order weakly. It reverses it strictly when `ē_i < ē_j`, `ē_i < na` and `a < ē_j`. All transfers vanish if and only if all capacities are at most `a`, or all are at least `na`, or all capacities are equal. `InteriorEmissions` includes equality at `na`.
5. A valid game with at most four players exists, and every such game has nonnegative IDP for every equilibrium, cooperative optimum, player and nonnegative time.
6. For every natural number `n ≥ 5`, a valid game with exactly `n` players exists, together with an equilibrium, a cooperative optimum and a player whose IDP at zero is negative.

These are `Holds` and `Witness` statements about the existing Setup. They do not claim a `StrictlyWeaker` comparison or a better numerical bound on a published worst-case quantity. The stock-independent equilibrium is unique by the separately cited domain lemma, not by an additional conjunct here. The shape and slope statements about `D_n` are proved in the claim's supporting lemmas. They support, but are not separately listed in, the main conjunction.

An arbitrary optimal emission profile need only equal the canonical constant profile almost everywhere after the starting time. The integrated-cost identity is valid for every optimum; the pointwise flow formula expressly uses the canonical emission and the optimum's stock. It does not assert pointwise equality of every representative of the optimal control.

## Soundness and verification

`python -B -m loopgt audit pollution_shapley` completed successfully (exit 0). All 47 audited targets report `proved`, including `LoopGT.PollutionShapley.ShapleySidePayments.shapleySidePayments`. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`; it uses no literature axioms. This supports trust level L1. The audit reports the Setup's review level as `human` and this claim's as `draft`, and expressly warns that draft statements can still change and do not yet count as reviewed results. The complete output is saved in this review's run directory as `audit.txt`. `python -B -m loopgt freeze check` also passed. The result cites no certificates (`certificates: []`), so there is no certificate input for `verify`.

The statement uses the frozen Setup faithfully. In particular it keeps common positive damage and abatement coefficients, nonnegative initial stock, the prescribed outsider benchmark and the restriction to constant feedback equilibria. The title, first model paragraph and summary do not extend the claim to heterogeneous damage coefficients or arbitrary stock-dependent equilibria. The boundary `ē_i = na` is correctly included in the zero-transfer case, even though its cooperative emission is zero. The singleton convention is stated explicitly. The six-player arithmetic example is separately marked L5; it is not passed off as an additional Lean-certified instance. The result remains a draft pending the repository's review and sealing process, rather than a final human-reviewed research result.

The proof's substantive steps are clipped quadratic minimization for each coalition size; counting Shapley marginal contributions; an Abel summation giving the transfer formula; identification of all cooperative optima almost everywhere; and differentiation of the resulting stock-affine value. The sign conclusion then needs a scalar lower bound for two, three and four players and explicit negative constructions for every larger size. I checked these steps in `Formula.lean`, `Index.lean` and `Proof.lean` and their referenced equilibrium and cooperative-optimum lemmas.

The quantifiers are not vacuous. With `ρ = δ = γ = 1`, `π = 2`, initial stock zero and two capacities `(0,2)`, all validity conditions hold, `a = 1`, and the transfers are `(3/4,−3/4)`. The zero emission path is admissible in every valid game. The domain lemmas construct the canonical Nash and cooperative profiles, including at the boundary, and prove cooperative optimality for every real starting stock and time used in the statement. Thus universal quantification over optimal profiles does not hide an impossible hypothesis. `Fin n` is inhabited because validity requires `n > 0`. For the final existential clause the proof gives capacities `(7/3,0,0,0,0)` at five players and `((n−1)/2,0,…,0)` for every `n ≥ 6`, with the same positive parameters.

The strongest soundness objection I considered was that the formula might concern an artificial cooperative profile or an empty equilibrium/optimum hypothesis, and that negative allocations might therefore be artifacts. The constructive equilibrium and optimum lemmas, the universal integrated-cost identity, and the independent computations below defeat that objection. A negative IDP is also not a contradiction of PZ03's time-consistency definition: that definition imposes the allocation identity, not nonnegativity. The submitted interpretation as an instantaneous net receipt is accurate.

## Refutation attempts

There was no `review_refutation.md` in the supplied result. I independently computed coalition costs by constrained quadratic minimization, enumerated all coalitions with exact rational Shapley weights, subtracted each player's own cooperative cost, and computed the IDP using the affine-stock derivative. Only then did I compare with the claimed `D_n` formula. The script and output are in this review's run directory (`refute.py`, `refute.txt`). These computations are diagnostic evidence, not substitutes for Lean verification.

All 992 grid and randomized checks passed. The 712 sorted grid profiles cover one through four players, zero and equal capacities, both sides of `a`, both sides of `na`, and equality at those thresholds. The 280 seeded random profiles cover one through seven players with positive rational model coefficients and nonnegative rational initial stocks. I tested the formula, budget balance, weak and strict transfer order, the three-case equivalence, and nonnegativity where `n ≤ 4`.

Specific checks give:

| Parameters/capacities, with `ρ = δ = γ = 1`, `π = 2` unless stated | Independent result |
| --- | --- |
| Two players, capacities `(0,2)`, zero stock | Transfers `(3/4,−3/4)` and IDPs `(3/4,5/4)` |
| Two players, capacities `(2,3)`, zero stock | Zero transfers, despite an active lower cooperative bound |
| Five players, capacities `(7/3,0,0,0,0)`, zero stock | First player's IDP `−2/15` |
| Six players, capacities `(3,7/6,7/6,7/6,7/6,7/6)`, zero stock | First player's IDP `−215/432`, agreeing with the labelled L5 example |
| Five players, capacities `(7/3,101/100,101/100,101/100,101/100)`, initial stock `1/100` | First player's IDP `−27997/300000`; every capacity, Nash emission and initial stock is positive |

I also checked the stated negative construction separately for every size from six through twelve. No counterexample emerged. The last five-player example is additional L5 evidence that the sign phenomenon is not confined to zero-capacity countries or zero initial stock. Continuity of the displayed formula makes a strict negative value persist under sufficiently small perturbations.

## Significance

The closest same-benchmark result I actually read is Benchekroun and Taherkhani's [CIREQ working paper, equation (11)](https://cireqmontreal.com/wp-content/uploads/cahiers/03-2013-cah.pdf). It explicitly assumes feasible unconstrained cooperative controls, which under common damage coefficients is `ē_i ≥ na` for every player, including equality. Its Shapley and IDP formulas therefore do not cover the clipped-coalition region at issue here. Luqman et al.'s [equation (35)](https://hrcak.srce.hr/file/316734) supplies the general-player interior IDP, so increasing the player count in PZ03's interior formula is not new.

A further important comparison is Xu and Tur's [2026 article](https://www.mdpi.com/2073-4336/17/3/28). It does handle emission caps and Shapley payment schedules, and Section 4.3 compares payments with individual flow payoffs. Thus the broad ideas of capped pollution games, Shapley transfers and payments differing from own payoffs are already present in nearby literature. Its outsiders use a worst-case benchmark, its damages switch randomly, and its displayed Shapley allocation remains a coalition sum. I did not find the present Nash-based transfer index, the necessary and sufficient three-case characterization, or the universal four-player guarantee and five-player onset there. Wu, Tur and Ye's [three-player hybrid model](https://arxiv.org/html/2504.12059v1) uses a different cooperation principle and restricts its sustainable trajectories to the interior apart from isolated times; it does not supply these conclusions either.

The strongest argument for a lower grade is that zero-sum transfers are immediate from Shapley efficiency, a stock-affine IDP follows by differentiation, and the interior zero-transfer result follows from printed formulas. I agree for those components alone. They do not establish the binding-bound characterization or the sharp number-of-players threshold. The certified constructions and universal sign theorem change the implementation conclusion outside the interior restriction: a nonnegative cost allocation is guaranteed up to four countries, but cannot be guaranteed from five onward, even away from zero capacities and stock. That extends the published interior calculation (rubric 4), concerns an ordinary capacity constraint across the full valid family (5), and is not a reparameterization of an interior formula (6). I therefore grade the combined result SUBSTANTIVE. I do not attribute an explicitly posed open problem to any paper.

Novelty confidence is conditional on the unread journal version and handbook chapter listed below. The working paper is evidence about its own contents, not a substitute for checking every change in the journal publication. Finding this threshold or the same full characterization in either unread source would lower the grade; it would not invalidate the verified identity.

## Required changes

none

## Source checks

I attempted every recorded DOI, arXiv identifier and link. Some resolvers or publisher endpoints refused retrieval; successful alternate copies are identified below. A failed endpoint was not evidence that the identifier was wrong. The records' `read` and notes describe the Researcher's access, and I distinguish that history from what I read independently. The recorded bibliographic information and the two PZ03 `uses` are accurate. There are no `improved_to` or `answered` entries requiring a stronger comparison, and the prose does not claim to answer a named published question.

| Source record | Text read by this reviewer | Check |
| --- | --- | --- |
| Petrosjan and Zaccour (2003), DOI `10.1016/S0165-1889(01)00053-7` | Full article transcription, including appendix, through the [full-text copy](https://www.academia.edu/34413115/Time_consistent_Shapley_value_allocation_of_pollution_cost_reduction); publisher metadata also checked | **right**. Section 5 is the model; Section 5.6 (15) is the three-player interior IDP. The `model` and `contains_result` roles with null numerical values are appropriate. |
| Luqman, Peng, Huang, Bibi and Ahmad (2018), DOI `10.1080/1331677X.2018.1515642` | Full [journal PDF](https://hrcak.srce.hr/file/316734), including relevant derivations and appendix | **right**. Equation (35) is the general-player interior formula. Volume year 2018 is correct despite the later online-publication date. |
| Wu, Tur and Ye (2025), arXiv `2504.12059` | Full [v1 HTML](https://arxiv.org/html/2504.12059v1), beyond the abstract described in the record | **right**. Different hybrid model and allocation principle. Clipped candidate controls are discussed, but Definition 1 restricts the sustainable regime used in the analysis. The record's limited statement about what was previously read is not a claim that the paper never writes a clipping formula. |
| Benchekroun and Taherkhani (2014), DOI `10.1007/s13235-013-0085-8` | [Publisher metadata, abstract and preview](https://link.springer.com/article/10.1007/s13235-013-0085-8); not full journal text | **right** for metadata and abstract; full content unverified. Correctly kept separate from the working paper. |
| Benchekroun and Taherkhani (2013), CIREQ Cahier 03-2013 | Full working-paper text, including equation (11) and Appendix A, from the [recorded PDF](https://cireqmontreal.com/wp-content/uploads/cahiers/03-2013-cah.pdf) | **right**. The common-damage specialization of (11) is non-strict `ē_i ≥ na`. Negative comparative derivatives of the IDP are not negative IDP levels. |
| Petrosyan and Zaccour (2018), DOI `10.1007/978-3-319-44374-4_12` | Bibliographic metadata and abstract through the [author's institution](https://pureportal.spbu.ru/en/publications/cooperative-differential-games-with-transferable-payoffs%280dc4592f-6d9c-472d-b3f0-4f88cf5a99e6%29.html); chapter text unavailable | **right** for bibliographic information; full content unverified. The record labels its possible relevance as speculation. |
| Xu and Tur (2026), DOI `10.3390/g17030028` | Full [publisher HTML](https://www.mdpi.com/2073-4336/17/3/28), beyond the abstract available to the Researcher | **right**. Emission caps, randomly switching damages and worst-case outsiders are accurately distinguished. The earlier access failure is historical; this review obtained the text. |

Every external publication explicitly cited in the submitted result files has a record. No correction to `sources.json` is required. PZ03 and Xu–Tur were on the inherited unread list but were read in this review; the two sources below remain unread in full.

## Suggestions

1. Add a brief comparison with Xu–Tur Section 4.3 to the public baseline discussion. It makes the narrower contribution clear: the Nash-based exact characterization and player-count threshold, rather than the general possibility of transfers under caps.
2. Consider including the positive-capacity, positive-stock five-player example above, either explicitly labelled L5 or proved as an instance. It explains the practical reach of the threshold more directly than the zero-capacity witness. This is not necessary for the current quantified theorem.
3. Keep the distinction between the canonical constant cooperative control and arbitrary almost-everywhere-equal optimal profiles explicit in future presentations of the instantaneous formula.

## Unverified sources

* H. Benchekroun and F. Taherkhani, *Adaptation and the Allocation of Pollution Reduction Costs*, Dynamic Games and Applications 4(1), 32–57 (2014), DOI 10.1007/s13235-013-0085-8.
  * The journal version could add binding-bound calculations or comparisons with own cooperative costs absent from the working paper. Such additions could lower the novelty grade. I read its abstract and preview and the full working paper, but cannot certify their equivalence. Confidence in the Lean conclusion is unaffected; confidence in priority is lower until this version is checked.
* L. A. Petrosyan and G. Zaccour, *Cooperative Differential Games with Transferable Payoffs*, Handbook of Dynamic Game Theory, Springer, 595–632 (2018), DOI 10.1007/978-3-319-44374-4_12.
  * This survey could contain a transfer calculation, a constrained pollution example or a sign observation that strengthens the baseline. Bibliographic metadata and abstract were accessible, but the chapter text was not; an attempted full-book download was refused. I have no affirmative evidence that it contains the exact threshold or characterization. The uncertainty limits novelty confidence, not the formal verification.

## Source records

none

SIGNIFICANCE: SUBSTANTIVE
VERDICT: APPROVE
