# Review of the challenge `budget_aggregation@every_norm_proportional`

Run `20261211T103618Z-setup_reviewer-claude-code-1444`. Reviewed: the JSON
file, the Lean file, `calibration.json` and `Calibration.lean`. Notes on
what a faithful statement must say were written from the question before any
Lean file of the unit was opened.

`stmt` asks Q22 as the register states it. A Lean file in the run directory,
not in the unit, proves two facts about how it reads:

*   `stmt` is equivalent to "in every valid environment with
    `3 ≤ numProjects` and `3 ≤ numVoters`, no mechanism is `StrategyProof`,
    `ParetoEfficient` and `Proportional`";
*   `¬ stmt` is equivalent to "some such environment has one". The `Witness`
    conjunct, which `Calibration.witness` proves, opens no second way to
    refute `stmt`.

The two modules and `Calibration.Proof` build (`lake build`), and `selftest`
and `freeze check` pass.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none | none | none | right: the question is yes or no, so the kind is `conjecture`, which has no side and no baseline |

## Definitions and statements

| Definition or statement | Source | Verdict | Note |
|---|---|---|---|
| JSON file | Q22 | right | `conjecture`: "a proof for all norms answers it, and so does one norm with such a mechanism", as `stmt` and `¬ stmt` |
| `environmentClass` | Q22, "for every norm, with m ≥ 3 and n ≥ 3" | right | `3 ≤ numProjects` and `3 ≤ numVoters`, neither strict nor exchanged; no condition on the norm. That it is a norm comes from `Environment.Valid` |
| `IsCounterexample` | Q22; [BXL27], Definitions 2, 1 and 7 | right | one mechanism with all three properties of the sealed Setup: deviations of one voter, the usual Pareto efficiency, the mean at single-minded profiles alone. No anonymity, neutrality or continuity |
| `stmt` | Q22; [BGSS25], Theorems 1 and 2, for the form | right | `Witness` and `Holds` over the same family and condition (`AGENTS.md`, rule 2); "no mechanism" inside "for every environment", so one triple of `n`, `m` and a norm refutes it |
| nontriviality | | right | the class is not empty, and the cited theorems settle the `l_1`, `l_∞` and strictly convex norms only. Some other norms are easy: for `\|v_0\| + \|v_1\|` with `n = m = 3`, at `(e_0, e_1, e_2)` the division `e_2` Pareto dominates `(1/3, 1/3, 1/3)`. That argument needs the mean to be dominated, which it is not for every norm |
| imports | | right | the Setup alone |
| docstring, [BXL27] | Section 2, Definitions 1, 2 and 7, Theorem 1 | right | Theorem 1 has `m ≥ 3` and `n ≥ 2` and sign proportionality, as the docstring says |
| docstring, [BGSS25] | arXiv:2402.15904v3, Theorems 1 and 2, Remark 1, Section 8 | right | the quotations agree with the text |

## Calibration

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `witness` | witness | the `l_1` environment with `(n, m) = (3, 3)` is valid and in `environmentClass`, the class that `stmt` quantifies over | right |
| `range` | distinguish, misreading 1 | `taxicab n m` is in the class exactly if `3 ≤ n` and `3 ≤ m`; counterexamples in valid environments with `(2, 3)` and `(3, 2)` | right: false with `2 ≤ n`, with no bound, or with `n = m = 3` alone |
| `everyNorm` | distinguish, misreading 2 | a valid environment whose norm is not strictly convex, not `l_p` and not symmetric is in the class | right: false for each of the three narrower classes |
| `oneEnvironment` | distinguish, misreading 3 | `stmt` implies, for each valid environment of the class alone, that it has no counterexample | right: about what `stmt` implies. With either of the first two misread forms, which are theorems, a proof of it would answer the question yes; `everyEnvironment` covers the third form too |
| `everyEnvironment` | distinguish, misreadings 3, 4 and 6, and the whole | `stmt` is equivalent to the question written out for all `n ≥ 3`, `m ≥ 3` and norms, without the predicates of the Setup | right: I checked the right side against the question. `N` is constrained only on vectors of sum 0, the only ones it is applied to |
| `normNotSeminorm` | distinguish, misreading 4 | the zero seminorm has the sizes and a counterexample but is not valid; `¬ stmt` gives a counterexample in a valid environment | right: under the misreading `¬ stmt` is a theorem (checked in Lean), so the last part would answer the question no |
| `exactProportions` | distinguish, misreading 5 | a mechanism with the weaker fairness conditions that is no counterexample; a counterexample that is not the mean everywhere | right: the first part is false with either weaker condition, the second with the mean at every profile |
| `paretoEfficiency` | distinguish, misreading 6 | a strategy-proof, proportional, unanimous, weakly efficient mechanism that is no counterexample; a counterexample that is neither unanimous nor range-respecting | right: the first part is false with unanimity or weak efficiency, the second with range-respect. Recomputed |
| `anyFunction` | distinguish, misreading 7 | a counterexample, for the zero seminorm, that is not anonymous, not neutral and not continuous | right: false if any of the three were added to `IsCounterexample`; added in `stmt` instead, `everyEnvironment` would have no proof. `Neutral` and `ContinuousInShares` agree with [BGSS25], Definitions 6 and 7 |
| `singleDeviations` | distinguish, misreading 8 | `IsCounterexample` asks for no gain by one voter's report, and for nothing of coalitions | right: with `WeaklyGroupStrategyProof` a proof would have to show that the three properties exclude joint gains. A sharper target needs a counterexample with a joint gain: with at most two voters there is none, and in a valid environment of the class it would answer the question |
| `strictlyConvexNorms` | known | no counterexample for a strictly convex norm, `m ≥ 3` and `n ≥ 3` | right: [BXL27], Theorem 1, since proportionality implies sign proportionality; its class has a witness |
| `taxicabThree` | known | no counterexample for the `l_1` norm with `n = m = 3` | right: [BGSS25], Theorem 1, whose proof I read for this case |

Each of the eight misreadings is ruled out by a `distinguish` target about
the challenge's own definitions. No target has a hypothesis that cannot
hold: the only ones are `stmt` and `¬ stmt`, which the role file allows, and
the ranges of `n` and `m`. Divisions, profiles and mechanisms exist in every
environment that a target names. No target assumes the answer to the
question on an instance, and the two that state it for some instances,
`strictlyConvexNorms` and `taxicabThree`, rest on published theorems.

I recomputed the box median `B` and the uniform box median `U` in exact
arithmetic on the divisions with denominator 6: both are divisions,
strategy-proof, proportional and unanimous there, `B` is Pareto efficient,
and `U` is weakly efficient but not Pareto efficient, as the docstrings say.

The two records of `every_norm_proportional/sources.json` are right: the
Crossref records of both DOIs agree on title, authors, venue and year, the
DOI of [BXL27] and the arXiv link open, and the publisher's page of [BGSS25]
refuses automated access, as its record says.

## Unverified sources

none

## Required changes

none

## Suggestions

none

## Open choices

1.  The form of the answer. The question's two answers are `stmt` and
    `¬ stmt`. An impossibility for one more norm, or for some `n` and `m`
    only, solves neither. That is what the question says.
2.  What a mechanism may depend on. It may depend on `n`, on `m` and on the
    norm, which is the Setup's reading of the model and the weakest way to
    refute `stmt`.
3.  The domain of the norm. It is a norm on the differences of divisions, as
    in [BXL27], Section 2, not on all of `ℝ^m`. Every norm on the subspace
    extends, so the question is the same.

## Doubts for a human

none

VERDICT: APPROVE
