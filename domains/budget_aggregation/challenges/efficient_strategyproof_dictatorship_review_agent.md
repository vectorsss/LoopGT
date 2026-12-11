# Review of the challenge `budget_aggregation@efficient_strategyproof_dictatorship`

Run `20261211T085705Z-setup_reviewer-claude-code-cf24`. Reviewed: the JSON
file, the Lean file, `calibration.json` and `Calibration.lean`. The question
and the sources were read, and notes on what a faithful statement must say
were written, before the Lean files were opened.

`stmt` asks Q19 as the register states it. Two checks in Lean, in the run
directory and not in the unit, confirm how it reads:

*   `stmt` is equivalent to "some valid environment is in
    `environmentClass`, and in every valid environment with
    `IsLp 2`, `4 ≤ numProjects` and `3 ≤ numVoters` every mechanism with
    `StrategyProof` and `ParetoEfficient` has `Dictatorship`";
*   `¬ stmt` is equivalent to "some valid environment in
    `environmentClass` has a mechanism with `IsCounterexample`". So the
    `Witness` conjunct, which `Calibration.witness` proves, opens no second
    way to refute `stmt`.

Both modules build (`lake build`), and so does `Calibration.Proof`.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none | none | none | right: the question is yes or no, the kind is `conjecture`, which has no side and no baseline |

## Definitions and statements

| Definition or statement | Source | Verdict | Note |
|---|---|---|---|
| JSON file | Q19 | right | `conjecture`: a proof and a counterexample both answer the question |
| `environmentClass` | Q19, "with the l_2 norm, m ≥ 4 and n ≥ 3" | right | `IsLp 2` with real exponents, `4 ≤ numProjects`, `3 ≤ numVoters`; neither inequality is strict, and the two are not exchanged |
| `IsCounterexample` | Q19; [BXL27], Definitions 2, 1 and 5 | right | one voter's deviations, weak inequality; efficiency at every profile against every division; the negation of "one voter for every profile". The mechanism is any function |
| `stmt` | Q19 | right | `Witness` and `Holds` over the same family and condition (`AGENTS.md`, rule 2); every environment of the class, every mechanism |
| imports | | right | the Setup alone, which imports the Core and Mathlib |
| docstring, [BXL27] Proposition 1 | [BXL27], Section 4.1 | right | unanimity and weak group strategy-proofness, every strictly convex norm, `m ≥ 3`, `n ≥ 2` |
| docstring, [BBGPSS26] Theorem 5.3(b) and Lemma 5.2 | arXiv:2608.01228v1, Section 5 and Appendix C | right | both quotations agree with the text; the group of Lemma 5.2 is nonempty and proper |
| docstring, "neither source poses the question or answers it for any n ≥ 3" | [BXL27], Section 5; [BBGPSS26], Section 6 | right | [BXL27] names only the space of strategy-proof mechanisms as open |
| docstring, "with three projects the answer is no" | none | right | the rotated median; `Stmt_singleVoterDeviations` proves it for `n = m = 3` |

## Calibration

"False under the misreading" means: if the named definition carried the
misreading, the target would be refutable.

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `witness` | witness | `euclidean 3 4` is valid and in `environmentClass`, the class that `stmt` quantifies over | right |
| `range` | distinguish, misreading 1 | the `l_2` environment is in the class exactly if `3 ≤ n` and `4 ≤ m` | right: false under `m ≥ 3`, under the exchange, under `n ≥ 2` and under a strict inequality. It also rules out a class of one pair |
| `euclideanOnly` | distinguish, misreading 2 | unit divisions are `√2` apart throughout the class; a valid, strictly convex `l_3` environment and a valid `l_1` environment with `(3, 4)` are outside | right: false under strict convexity, under any `l_p` with `p > 1` and under any norm |
| `distanceFormula` | distinguish, misreading 3 | the squared disutility is `∑ (p_j - q_j)²` throughout the class, which is not empty; the maximum norm is outside | right: false under the maximum norm (`1`, not `2`) and under the exponent `0` (empty class) |
| `everyPair` | distinguish, misreading 4 | `stmt` is equivalent to the question written out for all `n ≥ 3`, `m ≥ 4`, without the Setup's predicates | right: the strongest target. I checked its right side against the question: single-voter deviations, dominators over all divisions, one `D` before `∀ P`. It is about what `stmt` says and assumes no answer. Under "one pair" or "some pair" it would not be refutable but would have no proof short of settling cases of the question, as the docstring says; a proved equivalence therefore does separate them |
| `twoVoters` | known | `n = 2`, `m ≥ 3`: no counterexample | right: the hypotheses and the hard direction of [BBGPSS26], Theorem 5.3(b) |
| `singleVoterDeviations` | distinguish, misreading 5 | at `(3, 3)` some counterexample is not weakly group strategy-proof | right: false if `IsCounterexample` used `WeaklyGroupStrategyProof`. I recomputed the example: `(1/2, 1/2, 0)`, then `(3/4, 0, 1/4)`, squared distances `1/2 → 1/8` and `3/2 → 9/8` |
| `efficiencyNotUnanimity` | distinguish, misreading 6 | at `(2, 3)` a strategy-proof, unanimous mechanism that is no dictatorship is no counterexample | right: false if `IsCounterexample` used `Unanimous` |
| `oneDictator` | distinguish, misreading 7 | `lowerReport` is a counterexample although its outcome is always a report and the voters `0` and `1` determine it when they agree | right: false if `¬ Dictatorship` were the negation of either weaker conclusion |
| `onlyDictatorship` | distinguish, misreading 8 | a dictatorship is strategy-proof and efficient and no counterexample; `lowerReport` is one and is neither anonymous nor sign proportional | right: the first part is false without `¬ Dictatorship`, the second with `Anonymous` or `SignProportional` in its place or added |

Every misreading of the task is ruled out by a target about the challenge's
own definitions: `environmentClass`, `IsCounterexample` or `stmt`. Every
hypothesis can hold: the class has an instance by `witness`, the ranges of
`n` and `m` are not empty, and the divisions of `m ≥ 1` projects, hence the
profiles and mechanisms, exist. No target assumes the answer on other
instances. The targets outside the class, at `(2, m)`, `(3, 2)` and
`(3, 3)`, are sound tests, because `IsCounterexample` is one definition for
every environment and `stmt` uses that definition.

The two records of `efficient_strategyproof_dictatorship/sources.json` are
right: the DOI resolves, its Crossref record agrees on title, authors, volume,
article and year, and the arXiv record agrees on title, authors, version and
date.

## Required changes

none

## Suggestions

1.  `Stmt_twoVoters` states one direction of Theorem 5.3(b), which says "if
    and only if". The other, that a dictatorship is strategy-proof and
    Pareto efficient, is tested only at `(3, 4)`, in
    `Stmt_onlyDictatorship`. That is enough; the docstring could say so.

## Open choices

1.  The form of the answer. The question accepts a proof for all `n` and `m`
    or one mechanism; the challenge makes them `stmt` and `¬ stmt`. A result
    for some pairs only, such as `n = 3`, solves neither.
2.  A mechanism for one environment. It may depend on `n` and `m`, and is not
    assumed continuous or anonymous. This is the Setup's reading of the model
    and the question adds nothing to it.
3.  The norm is fixed by `IsLp 2` on the space of differences rather than by
    naming one environment. For given `n` and `m` it determines the
    environment, so the two agree.

## Doubts for a human

none

## Unverified sources

none

VERDICT: APPROVE
