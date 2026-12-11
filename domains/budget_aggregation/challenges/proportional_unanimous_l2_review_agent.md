# Review of the challenge `budget_aggregation@proportional_unanimous_l2`

Run `20261211T092125Z-setup_reviewer-claude-code-0353`. Reviewed: the JSON
file, the Lean file, `calibration.json` and `Calibration.lean`. Notes on
what a faithful statement must say were written from the question before any
file of the unit was opened.

`stmt` asks Q20 as the register states it. A Lean file in the run directory,
not in the unit, proves two facts about how it reads:

*   `stmt` is equivalent to "every valid environment with `IsLp 2`,
    `3 ≤ numProjects` and `2 ≤ numVoters` has one mechanism that is
    `StrategyProof`, `Unanimous` and `Proportional`";
*   `¬ stmt` is equivalent to "some valid environment of `environmentClass`
    has no such mechanism". The `Witness` conjunct, which
    `Calibration.witness` proves, opens no second way to refute `stmt`.

The two modules and `Calibration.Proof` build (`lake build`). The domain has
no checker, and `selftest` and `freeze check` pass.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none | none | none | right: the question is yes or no, so the kind is `conjecture`, which has no side and no baseline |

## Definitions and statements

| Definition or statement | Source | Verdict | Note |
|---|---|---|---|
| JSON file | Q20 | right | `conjecture`: a mechanism for every pair and a proof of none for some pair both answer the question, as `stmt` and `¬ stmt` |
| `environmentClass` | Q20, "with the l_2 norm, m ≥ 3 and n ≥ 2" | right | `IsLp 2`, with real exponents, from the Setup; `3 ≤ numProjects` and `2 ≤ numVoters`, neither strict nor exchanged. For given `n` and `m` it fixes the norm |
| `IsDesired` | Q20; [BXL27], Definitions 2, 4 and 7 | right | one mechanism with all three: single-voter deviations, unanimity at every division, exact proportions at single-minded profiles. Nothing is added: no anonymity, neutrality or continuity |
| `stmt` | Q20 | right | `Witness` and `Holds` over the same family and condition (`AGENTS.md`, rule 2); `∃ A` inside `∀ E`, so that the mechanism may depend on `n` and `m` |
| nontriviality | | right | the class is not empty, and neither `stmt` nor `¬ stmt` follows from the two cited results with a stronger property. I know of no easy argument either way: medians in orthogonal coordinates, the obvious candidates, miss proportionality (`R` gives `(1/3, 1/3, 1/3)` at `(e_0, e_2)`), but they are not all strategy-proof mechanisms on the simplex |
| imports | | right | the Setup alone |
| docstring, [BXL27] | Section 2, Definitions 2, 4 and 7, Corollaries 1 and 3, Section 5 | right | the quotations agree with the text. Corollaries 1 and 3 name proportionality in brackets, with `m ≥ 3` and `n ≥ 2` |
| docstring, [FPPV21] | arXiv:1905.00457v2, Definition 2.3 and Section 7 | right | the quotation agrees with the text |
| docstring, "neither source asks for the three properties together, and neither answers the question" | both texts | right | |

## Calibration

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `witness` | witness | the `l_2` environment with `(n, m) = (2, 3)` is valid and in `environmentClass`, the class that `stmt` quantifies over | right |
| `everyPair` | distinguish, misreading 1 | `stmt` is equivalent to the question written out for all `n ≥ 2` and `m ≥ 3`, without the Setup's predicates | right: I checked the right side against the question. It is about what `stmt` says and assumes no answer. With "some pair" or "no pair" in `stmt`, the equivalence would have no proof short of settling cases of the question, so a proved one tells them apart |
| `euclideanOnly` | distinguish, misreading 2 | unit divisions are `√2` apart throughout the class; a strictly convex `l_3` environment and an `l_1` environment, both valid with `(2, 3)`, are outside | right: false under `StrictlyConvex`, under `IsLp p` for some `p > 1` and under any norm |
| `exactProportions` | distinguish, misreading 3 | with `l_2` and `(2, 3)` a strategy-proof, unanimous mechanism with both weaker properties is not desired | right: false if `IsDesired` used `SignProportional` or `SingleMindedPositiveShare`. Recomputed |
| `range` | distinguish, misreading 4 | `euclidean n m` is in the class exactly if `2 ≤ n` and `3 ≤ m` | right: false for each range that the misreading lists |
| `threeProperties` | distinguish, misreading 5 | for each property, a mechanism with the other two is not desired | right: false if any one were dropped. Its third part, at `(1, 2)`, is outside the class, which is sound: `IsDesired` is one definition for every environment. Separate `∃ A` cannot be stated with `IsDesired E A`, and `everyPair` rules it out in `stmt` |
| `distanceFormula` | distinguish, misreading 6 | the squared disutility is `∑ (p_j - q_j)²` throughout the class, which is not empty; the maximum norm is outside | right: false under the maximum norm (`1`, not `2`) and under the exponent `0` (empty class) |
| `weakVersions` | distinguish, misreading 7 | in `box` some desired mechanism is neither Pareto efficient nor weakly group strategy-proof | right: false if `IsDesired` had `ParetoEfficient` or `WeaklyGroupStrategyProof` instead. Recomputed: at distance `1/4` from both, where `1/8` is possible |
| `anyFunction` | distinguish, misreading 8 | in `box` some desired mechanism is not anonymous, not neutral and not continuous | right: false if `IsDesired` had any of the three added; added in `stmt` instead, `everyPair` would fail. `Neutral` agrees with [FPPV21], Section 2, and `ContinuousInShares` is continuity. Recomputed |
| `twoProjects` | known | a desired mechanism for `(n, m) = (2, 2)` | right: [BBGPSS26], Theorem 4.6, gives strategy-proofness and efficiency, hence unanimity, and [FPPV21], Proposition 3.2, proportionality |
| `strongerVersions` | known | for `n ≥ 2` and `m ≥ 3`, no desired mechanism is also Pareto efficient, or weakly group strategy-proof | right: [BXL27], Corollaries 1 and 3, under their hypotheses |

Each of the eight misreadings is ruled out by a target about the challenge's
own definitions. Every hypothesis can hold: `witness` gives the class an
instance, the ranges of `n` and `m` are not empty, and for `m ≥ 1` divisions,
profiles and mechanisms exist. No target assumes the answer to the question
on any instance. The targets with the norm of `box` or with `m = 2` need a
desired mechanism, whose existence inside the class is the open question, and
their docstring says so.

I recomputed the examples (`R`, `B`, the changed `B`, the mean) in exact
arithmetic on the divisions with denominator 12: strategy-proofness,
unanimity, proportionality and each failure agree with the docstrings.

The three records of `proportional_unanimous_l2/sources.json` are right: both
DOIs resolve, their Crossref records agree on title, authors, volume, article
and year, and the arXiv records agree on title, authors, version and date.

## Unverified sources

none

## Required changes

none

## Suggestions

1.  `Stmt_twoProjects` states the known case for two voters only. The cited
    theorems give it for every `n ≥ 1`. Two voters are enough to test
    `IsDesired`.

## Open choices

1.  The form of the answer. The challenge makes the question's two answers
    `stmt` and `¬ stmt`. A mechanism for some pairs only, such as `n = 2` and
    `m = 3`, solves neither, while an impossibility for one pair proves
    `¬ stmt`. That is what the question says.
2.  A mechanism for each environment. It may depend on `n` and `m`, and is
    not assumed continuous, anonymous or neutral. This is the Setup's reading
    of the model, and the question adds nothing to it.
3.  The norm is fixed by `IsLp 2` on the space of differences, not by naming
    one environment. For given `n` and `m` the two agree.

## Doubts for a human

none

VERDICT: APPROVE
