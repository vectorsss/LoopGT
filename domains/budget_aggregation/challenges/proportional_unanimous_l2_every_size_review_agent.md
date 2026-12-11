# Review of the challenge `budget_aggregation@proportional_unanimous_l2_every_size`

Run `20261211T182345Z-setup_reviewer-claude-code-9852`. Reviewed: the JSON
file, the Lean file, `calibration.json` and `Calibration.lean`. Notes on
what a faithful statement must say were written from the question before any
file of the unit was opened.

`stmt` asks Q31 as its owner states it. A Lean file in the run directory,
not in the unit, proves that `¬ stmt` is equivalent to "some valid
environment with `IsLp 2`, `3 ≤ numProjects` and `2 ≤ numVoters` has a
mechanism that is `StrategyProof`, `Unanimous` and `Proportional`". So the
`Witness` conjunct opens no second way to refute `stmt`. The audited target
`everyPair` says the same about `stmt` without the Setup's predicates.

The challenge, its `Calibration` and `Calibration.Proof` build (`lake
build`). `selftest budget_aggregation`, `status` and `freeze check` pass.
The challenge takes no certificate.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none | none | none | right: the question is yes or no, so the kind is `conjecture`, which has no side and no baseline |

## Definitions and statements

| Definition or statement | Source | Verdict | Note |
|---|---|---|---|
| JSON file | Q31 | right | `conjecture`: "no such mechanism at any size" is `stmt`, a mechanism at one size is `¬ stmt` |
| `environmentClass` | Q31, "Euclidean norm, `n ≥ 2`, `m ≥ 3`" | right | `IsLp 2` of the Setup, with real exponents; `3 ≤ numProjects` and `2 ≤ numVoters`, neither strict nor exchanged. For given `n` and `m` it fixes the norm |
| `IsCounterexample` | the owner's three definitions; [BXL27], Definitions 2, 4 and 7 | right | the Setup's predicates: every profile, voter and report, weak inequality, distance from the true ideal; unanimity at every division; exact shares at every profile of unit vectors. `(1/n) ∑_i p_ij` at such a profile is the owner's `|{i : p_i = e_j}| / n`. Nothing is added |
| `stmt` | Q31 | right | `Witness` and `Holds` over the same family and condition (`AGENTS.md`, rule 2); "for every environment, for every mechanism, not", so each pair `(n, m)` counts on its own |
| nontriviality | | right | the class has an environment for every pair; no condition excludes all mechanisms. With `l_2`, strategy-proofness and unanimity alone are met by the rotated median, so the refutation of all three has content |
| imports | | right | the Setup alone |
| docstring, [BXL27] | Section 2, Definitions 2, 4 and 7, Corollaries 1 and 3 | right | both corollaries name proportionality in brackets, with `m ≥ 3` and `n ≥ 2`; Corollary 3 is for every strictly convex norm, which includes `l_2` |
| docstring, [FPPV21] | arXiv:1905.00457v2, Definition 2.3, Theorem 4.4, Sections 6 and 7 | right | Section 6 gives moving phantom mechanisms that are proportional and range respecting; the quotation from Section 7 agrees with the text |
| docstring, "neither source asks for the three properties together with the `l_2` norm, and neither answers the question" | both texts | right | [BXL27], Section 5, proposes to look for `l_2` mechanisms with a weaker efficiency and names no such combination |
| docstring, the earlier challenge `proportional_unanimous_l2` | its Lean file and the proof of its refutation | right | the proof applies the conjecture to two voters and three projects. `stmt` is stronger than the negation of that conjecture |

## Calibration

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `witness` | witness | the `l_2` environment with `(n, m) = (2, 3)` is valid and in the class of `stmt` | right |
| `everyPair` | distinguish, misreadings 1 and 2 | `stmt` is equivalent to the question written out for all `n ≥ 2` and `m ≥ 3` | right: I checked the right side against the owner's definitions. It assumes no answer. With "some pair", or a further hypothesis on the mechanism, in `stmt`, the equivalence has no proof short of settling cases of the question |
| `weakVersions` | distinguish, misreading 2 | in `box` some counterexample is neither Pareto efficient nor weakly group strategy-proof | right: false with either stronger property in `IsCounterexample` |
| `anyFunction` | distinguish, misreading 2 | in `box` some counterexample is not anonymous, not neutral and not continuous | right: false with any of the three added. `Neutral` and `ContinuousInShares` agree with [FPPV21], Section 2 |
| `euclideanOnly` | distinguish, misreading 3 | the disutility is `√(∑ (p_j - q_j)²)` throughout the class; environments with the `l_3`, the `l_1` and the maximum norm are outside | right: false for each class of norms that the misreading lists |
| `range` | distinguish, misreading 4 | `euclidean n m` is valid and in the class exactly if `2 ≤ n` and `3 ≤ m`; at `(1, 3)` the voter's report is a counterexample | right: both directions, for every pair |
| `exactProportions` | distinguish, misreading 5 | with `l_2` and `(2, 3)` a strategy-proof, unanimous mechanism with sign proportionality and single-minded positive share is no counterexample | right: false with either weaker property, and false with `∃ j, ∀ i` in `SingleMinded`, which follows from unanimity |
| `everyReport` | distinguish, misreading 6 | the mean and the first mixed report are no counterexample; one voter's report is one | right: part 1 is false for "only single-minded profiles" and "some report", part 2 for "only unit vectors as reports", part 3 for a strict inequality and for distances from the report |
| `everyDivision` | distinguish, misreading 7 | at `(1, 2)` a strategy-proof, proportional mechanism, unanimous at unit vectors, is no counterexample | right: false without `Unanimous`, or with unanimity at unit vectors only |
| `notTheMean` | distinguish, misreading 8 | at `(2, 2)` some counterexample is not the mean | right: false with the mean at every profile |
| `twoProjects` | known | a counterexample at `(2, 2)` | right: [BBGPSS26], Theorem 4.6, gives strategy-proofness and efficiency, hence unanimity; [FPPV21], Proposition 3.2, proportionality. With `m = 2` the `l_2` and `l_1` distances are proportional |
| `strongerVersions` | known | for `n ≥ 2` and `m ≥ 3` no counterexample is Pareto efficient, and none is weakly group strategy-proof | right: [BXL27], Corollaries 1 and 3, under their hypotheses |

Each of the eight misreadings is ruled out by a target about the challenge's
own definitions. Every hypothesis can hold: the ranges of `n` and `m` are
not empty, and for `n, m ≥ 1` divisions, profiles and mechanisms exist. No
target assumes the answer to the question. The targets that need a
counterexample take it outside the class, at one voter, two projects or the
norm of `box`, and the docstring says so; this is sound, because
`IsCounterexample` is one definition for every environment.

I recomputed the box median, the changed box median, the rotated median, the
mean and the first mixed report in exact arithmetic on the 91 divisions with
denominator 12: each property that the docstrings claim or deny agrees on
that grid.

The three records of `proportional_unanimous_l2_every_size/sources.json` are
right: both DOIs resolve to the publisher, their Crossref records agree on
title, authors, volume, article and year, and the arXiv records agree on
title, authors, version and date.

## Unverified sources

none

## Required changes

none

## Suggestions

1.  `Stmt_twoProjects` states the known case for two voters only. The cited
    theorems give it for every `n ≥ 1`. Two voters are enough to test
    `IsCounterexample`.

## Open choices

1.  The form of the answer. A proof for some pairs only, for example all even
    `n` with `m = 3`, solves nothing here, while a mechanism for one pair
    proves `¬ stmt`. That is what "Answered when" says.
2.  The mechanism is for one environment, so it may depend on `n` and `m`.
    This is the Setup's reading of the model. For a statement that no
    mechanism exists at any size, it is the strongest reading, and the
    owner's.
3.  The norm is fixed by `IsLp 2` on the space of differences, not by naming
    one environment. For given `n` and `m` the two agree.

## Doubts for a human

none

VERDICT: APPROVE
