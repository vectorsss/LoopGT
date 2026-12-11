# Review of the challenge `budget_aggregation@mean_distance_l1_many_projects`

Run `20261211T095505Z-setup_reviewer-claude-code-36d9`. Reviewed: the JSON
file, the Lean file, `calibration.json` and `Calibration.lean`. Notes on
what a faithful statement must say were written from the question, [CCP24]
and the Setup before any file of the unit was opened.

`stmt` asks Q21 as the register states it. A Lean file in the run directory,
not in the unit, proves from the three standard axioms how it reads:

*   `stmt` is equivalent to "for some `ε > 0`, every valid environment with
    `IsLp 1` has a strategy-proof mechanism `A` with
    `∑_j |A(P)_j - (1/n) ∑_i p_ij| ≤ 2 - ε` at every profile `P`";
*   `¬ stmt` is equivalent to "for every `ε > 0` some valid environment with
    `IsLp 1` has, for every strategy-proof mechanism, a profile at distance
    above `2 - ε`". The `Witness` conjunct, which `Calibration.witness`
    proves, opens no second way to refute `stmt`;
*   `exceedsDistance E r` gets weaker as `r` decreases.

The two modules and `Calibration.Proof` build (`lake build`). The domain's
`selftest` and `freeze check` pass.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none | none | none | right: the question is yes or no, so the kind is `conjecture`, which has no side and no baseline |

## Definitions and statements

| Definition or statement | Source | Verdict | Note |
|---|---|---|---|
| JSON file | Q21 | right | `conjecture`: "a proof or a refutation answers it", as `stmt` and `¬ stmt` |
| `lOneEnvironments` | Q21, "with the l_1 norm"; [CCP24], Section 2 | right | `IsLp 1` of the Setup, with real exponents: `(∑ |v_j|^1)^(1/1)`, which is `∑ |v_j|`. For given `n` and `m` it fixes the norm, and nothing else is asked of `n` and `m` |
| `distanceToMean` | Q21; [CCP24], equation (3) | right | the sum over the projects, not Mathlib's norm of `Fin m → ℝ`; `1 / n` is a division of reals |
| `StaysWithin` | Q21; [CCP24], Section 2 and Definition 1 | right | one mechanism, strategy-proof, with a bound at every profile that is not strict ("no larger than α"). Nothing is added: not proportional, anonymous or a moving phantom mechanism |
| `exceedsDistance` | Q21 | right | its negation is "some mechanism stays within `r`"; weaker as `r` decreases |
| `stmt` | Q21 | right | `ε` is bound outside `NeverExceeds`, so one constant serves all `n` and `m`; the mechanism is bound inside, so it may depend on them. `Witness` has the same family and condition (`AGENTS.md`, rule 2) |
| nontriviality | | right | neither answer is immediate. A dictatorship gives `2 - 2/n` and a constant mechanism `2 - 2/m`, neither bounded away from `2`; the general lower bound that [CCP24] proves is `1/2` (Theorem 6), and Theorems 9 and 10 are about particular mechanisms |
| imports | | right | the Setup alone |
| docstring, [CCP24] | arXiv:2203.09971v1, Sections 2 and 5, Definition 1 | right | both quotations agree with the text |
| docstring, [FS24] | arXiv:2309.02613v2, Corollary 10 | right | the Ladder mechanism is within `2/3`, `1`, `3/2` and `5/3` for `m = 3, 4, 5, 6`, for every `n`; for `m > 6` the text says that the method does not beat `2` |
| docstring, [BXL27] | Section 2, Definition 2 | right | |
| docstring, `n = 1` and `m = 1` | [CCP24], Section 2, has `n, m ≥ 2` | right | both added cases have distance `0`, so the answer is the same |

## Calibration

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `witness` | witness | the `ℓ_1` environment with `(n, m) = (2, 2)` is valid and in `lOneEnvironments`, the class that `stmt` quantifies over | right |
| `oneConstant` | distinguish, misreading 1 | `stmt` is equivalent to the question written out for all `n, m ≥ 1`, with one `r < 2` bound first, without the predicates of the Setup and the challenge | right: I checked the right side against the question. It is about what `stmt` says and assumes no answer. With `ε` after `n` and `m`, or either fixed, `stmt` would be an easy theorem and the equivalence would settle the question, so a proved one tells them apart |
| `fullDistance` | distinguish, misreading 2 | from `e_0` to the mean of `(e_1, e_1)` the distance is `2` | right: false under the maximum norm and half the `ℓ_1` distance (`1`) and under `ℓ_2` (`√2`) |
| `lOneOnly` | distinguish, misreading 3 | every `n, m ≥ 1` has a valid environment in the class; the disutility is the `ℓ_1` distance throughout; `ℓ_2`, `4‖·‖_1` and `(1/4)‖·‖_1` are outside, at valid environments | right: the second part is false for "every norm" and for "some norm", and the distance to the mean does not use `E.norm` at all |
| `oneMechanism` | distinguish, misreading 4 | at `(2, 2)` no strategy-proof mechanism stays within `r < 1/2`, though `0` is reached after the profile, at single-minded profiles, or without strategy-proofness | right: its first part is false under each of the three, as its other parts show. Recomputed |
| `someMechanism` | distinguish, misreading 5 | at `(2, 2)` the environment has no value above `1`, though the constant mechanism `e_0` is strategy-proof and does not stay within `1` | right: false if `exceedsDistance` said "some strategy-proof mechanism is farther" |
| `onlyStrategyProof` | distinguish, misreading 6 | `nearerUnit` stays within `3/2` and is not proportional, anonymous, neutral, continuous, unanimous or Pareto efficient | right: false if `StaysWithin` had any of them added, or asked for a moving phantom mechanism, which is anonymous; added in `stmt` instead, `oneConstant` would be another statement. `Neutral` and `ContinuousInShares` agree with [CCP24], Section 2. Recomputed |
| `meanOfReports` | distinguish, misreading 7 | `(1/2, 1/2)` is at distance `0` at the profile `(e_0, e_1)` | right: the sum, the zero vector and the mean of the distances each give `1` |
| `noDegenerate` | distinguish, misreading 8 | the environment with `n = m = 0` has `IsLp 1`, is not valid and is above every bound; no environment of the question is above `2` | right: with that environment let in, the last part is false. `oneConstant` rules it out in `stmt` too |
| `twoProjects` | known | at `(2, 2)` the value is above `r` exactly if `r < 1/2` | right: [CCP24], Theorem 2 for `≤ 1/2` and Theorem 6, whose proof has two voters, for `≥ 1/2` |

Each of the eight misreadings is ruled out by a target about the challenge's
own definitions. Every hypothesis can hold, and every variable has a value:
the environments are explicit or given by a `Witness`, and for `n, m ≥ 1`
divisions, profiles and mechanisms exist. No target assumes the answer to
the question on any instance.

I recomputed the examples with two voters and two projects (the uniform
phantom mechanism, the dictatorship, the constant mechanisms, `nearerUnit`
and the mean) in exact arithmetic on the divisions with denominator 24:
strategy-proofness and the largest distances, `1/2`, `1`, `2` and `1`, `3/2`
and `0`, agree with the docstrings.

The three records of `mean_distance_l1_many_projects/sources.json` are
right: the DOIs resolve, their Crossref records agree on title, authors,
volume, article or pages and year, and both arXiv versions open and hold the
cited text.

## Unverified sources

none

## Required changes

none

## Suggestions

1.  The header of `Calibration.lean` says that all examples have two voters
    and two projects. `Stmt_lOneOnly` also has one with three projects, and
    `Stmt_noDegenerate` one with none.
2.  The record of [FS24] says `read: full`, and its note that only the end of
    Section 6 was read. The note is what counts, and it is clear; I found
    nothing else in Sections 6 and 7 that bears on the question.

## Open choices

1.  Strategy-proof mechanisms only. [CCP24], Section 5, says "mechanism"; it
    can only mean a truthful one, since the mean itself has loss `0`. The
    register's question says "strategy-proof", and so does the challenge.
2.  One constant for all `n` as well as all `m`. [CCP24] speaks of "an
    arbitrary number of projects" and does not mention the voters; the
    register's question says "for every `n` and `m`". With `n` bounded, a
    dictatorship would answer it.
3.  A mechanism for each environment. It may depend on `n` and `m`, and is
    not assumed continuous, anonymous or neutral, as in the Setup.
4.  The form of the answer. A bound below `2` for some `m` only, as in
    [FS24], or for some class of mechanisms only, solves neither `stmt` nor
    `¬ stmt`. That is what the question says.

## Doubts for a human

none

VERDICT: APPROVE
