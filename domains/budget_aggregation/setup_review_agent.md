# Setup review (agent): budget_aggregation

Reviewer: Setup Reviewer, run `20261211T071452Z-setup_reviewer-claude-code-3c03`,
independent of the Modeler. Date: 2026-12-11.

Source: X. Bai, G. Xu and W. Li, *Strategy-proofness, Pareto efficiency, and
sign proportionality in budget aggregation with strictly convex norm-induced
preferences: An impossibility result*, Games and Economic Behavior 162 (2027)
104086, cited as [BXL27]. I read all 13 pages of `notes/sources/bai2026.pdf`
as text, and pages 3 to 5, with every definition, Theorem 1 and Corollary 1,
as page images too. My notes on the source, written before I opened the unit,
are in the run directory (`source_notes.md`). I opened the Modeler's
`setup_review.md` after I had read the unit.

Unit: `domains/budget_aggregation/domain.json`,
`lean/LoopGT/Domains/BudgetAggregation/Setup.lean`,
`lean/LoopGT/Domains/BudgetAggregation/Statements.lean`.

Commands run:

*   `python -m loopgt selftest budget_aggregation`: "checkers pass their
    fixtures" (the unit has no checkers).
*   `python -m loopgt status`: ledger OK. `python -m loopgt freeze check`:
    frozen files OK.
*   `lake build LoopGT.Domains.BudgetAggregation`: completes. The only
    warnings are the 16 `sorry` of `Proofs.lean`, which is not part of the
    unit. `python -m loopgt audit budget_aggregation` accordingly ends with
    `sorry` for the targets. No target is proved yet; this review judges what
    the targets say. I also went through the paper's proofs of Lemmas 1 to 5,
    Proposition 1, Theorem 1 and Corollaries 2 to 4 and found no gap that
    would make one of these targets false.
*   `lake env lean` on a scratch file of the run directory (`check.lean`), no
    errors. From the Setup alone it proves: `Valid` excludes `n = 0` and
    `m = 0`; in a valid environment the disutility is `0` only at the ideal
    division; `WeaklyGroupStrategyProof` implies `StrategyProof` through
    `S = {i}`; the SMPS condition is the source's wherever the maximum is
    attained; `Stmt_impossibility` yields Theorem 1 in the form "for every
    valid, strictly convex environment with `m ≥ 3` and `n ≥ 2` and every
    mechanism"; and `Stmt_nonempty` holds (`n = m = 1`).

## Degenerate instances

| Instance | Passage of the source that rules it out | Field of `Valid` |
|---|---|---|
| no voters, `n = 0` | Section 2: `N = [n]`, with `[k] = {1, ..., k}` "for every positive integer `k`" | `numVoters_pos` |
| no projects, `m = 0` (the simplex is empty) | the same passage, `M = [m]` | `numProjects_pos` |
| a "norm" that is `0` on a nonzero vector | Section 2: "Fix a norm" | `norm_definite` |
| a "norm" that is negative, not homogeneous or not subadditive | the same | excluded by the type `Seminorm` |
| a different norm for each voter | Section 2: "common to all voters" | excluded by the type: `Environment` has one norm |
| a division with a negative share, or with shares that do not sum to `1` | Section 2, the definition of the simplex | excluded by the type `Division` |
| a mechanism that is not defined at some profile, or leaves the simplex | Section 2: a function from profiles to the simplex | excluded by the type `Mechanism` |

The Setup admits these, and so does Section 2, so they are no gaps: one voter,
one or two projects, and a norm that is not strictly convex. The source's
theorems exclude them by hypothesis, and so do the statements. `Valid` demands
nothing that Section 2 does not.

## Definitions and statements

| Item | Source reference | Verdict | Note |
|---|---|---|---|
| `Division` | Section 2, the simplex | right | real, nonnegative, sum `1`, all coordinates |
| `unitDivision` | before Definition 6, `e_j` | right | |
| `diffSpace` | Section 2, "the linear space spanned by differences of feasible budget divisions" | right | the span itself |
| `Division.diff` | Section 2, `p - q` | right | |
| `Environment` | Section 2, `n`, `m` and the norm | right | the norm lives on `diffSpace`, as in the source |
| `Environment.Valid` | Section 2 | right | see the table above |
| `StrictlyConvex` | Section 2, the display for strict convexity | right | distinct unit vectors of the norm's domain, strict inequality |
| `IsLp` | Corollaries 1 and 5; footnote 1, "standard ambient spaces" | right | the restriction of the standard norm; real exponent |
| `Profile`, `Mechanism` | Section 2 | right | any function; no hidden assumption such as continuity |
| `disutility` | Section 2, `d(p, q)` | right | |
| `IsParetoEfficientAt`, `ParetoEfficient` | Definition 1 | right | weak for all, strict for one; any division may dominate; at every profile |
| `StrategyProof` | Definition 2 | right | weak inequality; true ideal `P i`; only voter `i`'s report changes |
| `jointReport` | Section 2, the profile of a joint report | right | members may report different divisions |
| `WeaklyGroupStrategyProof` | Definition 3 | right | nonempty `S`; some member does not gain. The weak notion, not that of Brandt et al. |
| `Unanimous` | Definition 4 | right | |
| `Dictatorship` | Definition 5 | right | `D` before `P` |
| `Anonymous` | footnote 2 | right | |
| `SingleMinded` | Definition 6 | right | every voter, each with a project of their own |
| `Proportional` | Definition 7 | right | single-minded profiles only; `1/n` in the reals |
| `SignProportional` | Definition 8 | right | single-minded profiles only; both inequalities strict |
| `SingleMindedPositiveShare` | Section 2.1, SMPS | right | without the maximum; equivalent, since the maximum is attained |
| `family` | Section 2 | right | |
| `Stmt_nonempty` | none; required of a Setup | right | says that a valid environment exists |
| `Stmt_memDiffSpaceIff` | Section 2; proof of Lemma 1 (dimension) | right | true because `m ≥ 1` |
| `Stmt_triangleEquality` | Section 2, the display before the definition of a mechanism | right | inequality and the equality case, all triples of divisions |
| `Stmt_lpStrictlyConvex` | Section 3, before Corollary 1 | right | with a witness for each `p` |
| `Stmt_l1NotStrictlyConvex` | Section 1, flat faces of the `ℓ_1` sphere | right | `m ≥ 3` is needed and is said; the source does not name it |
| `Stmt_implications` | Section 2.1, after Definitions 3, 4 and 8 | right | any norm, as in the source |
| `Stmt_dictatorshipProperties` | Proposition 1, "if" | right | strategy-proofness, Pareto efficiency and existence are added and said to be |
| `Stmt_reportOutcome` | Lemma 2 | right | the first sentence; the second is its iteration |
| `Stmt_twoVoterSegment` | Lemma 3 | right | `n = 2`, `m ≥ 2` |
| `Stmt_dictatorshipIff` | Proposition 1 | right | both directions, `m ≥ 3`, `n ≥ 2` |
| `Stmt_impossibility` | Theorem 1 | right | for each fixed norm, as Section 3 says after the theorem |
| `Stmt_lpImpossibility` | Corollary 1 | right | both versions, every real `p > 1` |
| `Stmt_anonymousImpossibility` | Corollary 2 | right | |
| `Stmt_groupImpossibility` | Corollary 3 | right | all three versions |
| `Stmt_positiveShareImpossibility` | Corollary 4 | right | |
| `Stmt_lpPositiveShareImpossibility` | Corollary 5 | right | every real `p > 1` |

Every `Holds` has its `Witness` for the same condition beside it. The
conditions of the theorems can hold: the `ℓ_2` norm with `m = 3` and `n = 2`.
The impossibility theorems are not true for a trivial reason: by
`Stmt_dictatorshipProperties`, mechanisms with all the properties but the
fairness one (or anonymity) exist.

## Source records

| Source | Text read | Verdict |
|---|---|---|
| X. Bai, G. Xu, W. Li, GEB 162 (2027) 104086 | yes, in full | right: authors, full names, title, volume, article number, year and DOI agree with the PDF and with Crossref; the DOI resolves to the Elsevier page |

## Required changes

none

## Suggestions

1.  [wording] The module docstring of `Statements.lean` says that the targets
    are "the facts that its Sections 1 and 2 state about the definitions" and
    then lists lemmas and theorems, and the `note` in `sources.json` says
    "Sections 1 and 2". `Stmt_lpStrictlyConvex` comes from Section 3, before
    Corollary 1, as its own docstring says. "Sections 1 to 3" would be exact.

## Open choices

*   **The instance is the environment.** Mechanisms are quantified inside each
    statement, so an impossibility is stated for every `n`, `m` and norm
    separately. This is the reading of Section 3, "Theorem 1 holds for every
    fixed common strictly convex norm".
*   **Strict convexity is a condition, not part of `Valid`.** Section 2 fixes
    any norm and then defines strict convexity.
*   **One norm for all voters.** The remark after Theorem 1 on "the subdomain
    where each voter has some strictly convex norm-induced preferences" is
    loose, but Section 2, the same remark's first sentence and every proof
    have a common norm.
*   **What the `ℓ_p` norm is on `diffSpace`.** The source writes no formula;
    the Setup takes the restriction of the standard norm of `ℝ^m`.
*   **SMPS without the maximum**, and **a joint report as a whole profile read
    on `S`**: equivalent to the source's forms.
*   **`m ≥ 3` in `Stmt_l1NotStrictlyConvex`**, which the source's remark on
    flat faces leaves out.

## Doubts for a human

none

VERDICT: APPROVE
