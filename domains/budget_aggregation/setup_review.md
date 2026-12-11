# Setup review: budget_aggregation

The Setup is frozen only after a human has ticked every box. Lean guarantees
that a proof matches the Setup. Only this review guarantees that the Setup
matches the intended model.

Source: X. Bai, G. Xu and W. Li, *Strategy-proofness, Pareto efficiency, and
sign proportionality in budget aggregation with strictly convex norm-induced
preferences: An impossibility result*, Games and Economic Behavior 162 (2027)
104086, https://doi.org/10.1016/j.geb.2026.104086, cited below as [BXL27].

## The model in short

$n$ voters, $m$ projects and one norm, common to all voters. A division is a
point of the simplex $\Delta_m$. Voter $i$ has an ideal division $p_i$, private
information, and the disutility $d(p_i, q) = \|p_i - q\|$ from the division
$q$. A mechanism is any function $\mathcal{A} : \Delta_m^n \to \Delta_m$ from
the reports to one division. The incentive notions are dominant-strategy ones:
no equilibrium, no beliefs, no randomisation. An instance of the domain is the
environment $(n, m, \|\cdot\|)$; mechanisms are quantified inside a statement.

## Degenerate instances

| Excluded instance | Source passage | Excluded by | Status |
|---|---|---|---|
| no voters, $n = 0$ | Section 2: "$N = [n]$ [...] where $[k] = \{1, \dots, k\}$ for every positive integer $k$" | `Environment.Valid.numVoters_pos` | [ ] |
| no projects, $m = 0$; then $\Delta_0$ is empty, and no voter has a report | the same passage, $M = [m]$ | `Environment.Valid.numProjects_pos` | [ ] |
| a seminorm that is not a norm: two divisions at distance $0$ | Section 2: "Fix a norm" | `Environment.Valid.norm_definite` | [ ] |
| a division with a negative share, or whose shares do not sum to $1$ | Section 2, the definition of $\Delta_m$ | the type `Division` | [ ] |
| the empty coalition in weak group strategy-proofness, for which "some $i \in S$" would be false | Definition 3: "every nonempty coalition" | `S.Nonempty` in `WeaklyGroupStrategyProof` | [ ] |

Not excluded, because the model of Section 2 has them: one voter ($n = 1$) and
one or two projects ($m \le 2$). The source's theorems rule them out by their
own hypotheses $m \ge 3$ and $n \ge 2$, and so do the statements here. Nor is
a norm that is not strictly convex excluded: Section 2 fixes any norm and then
defines strict convexity.

## Definitions

| Item | Source | Status | Notes |
|---|---|---|---|
| `Division m`: `share`, `share_nonneg`, `sum_share` | Section 2, $\Delta_m$ | [ ] | a structure of its own: Mathlib's `stdSimplex` is deprecated at the pinned version. Projects `0, ..., m-1` for the source's `1, ..., m` |
| `unitDivision j` | before Definition 6, $e_j$ | [ ] | |
| `diffSpace m` | Section 2: "the linear space spanned by differences of feasible budget divisions" | [ ] | the span, word for word; `Stmt_memDiffSpaceIff` says that it is $\{v : \sum_j v_j = 0\}$ |
| `Division.diff p q` | $p - q$ | [ ] | as an element of `diffSpace m` |
| `Environment`: `numVoters`, `numProjects`, `norm` | Section 2, $n$, $m$, $\lVert\cdot\rVert$ | [ ] | Mathlib's `Seminorm ℝ (diffSpace m)`: subadditive, $\lVert a v\rVert = \lvert a\rvert \lVert v\rVert$ |
| `Environment.Valid` | Section 2 | [ ] | $n, m \ge 1$, and the seminorm is a norm |
| `StrictlyConvex` | Section 2: $\lVert (x + y)/2 \rVert < 1$ for distinct unit vectors "in its domain" | [ ] | over the vectors of `diffSpace m` alone |
| `IsLp p` | Section 1 and Corollary 1, $\ell_p$ | [ ] | $\lVert v\rVert = (\sum_j \lvert v_j\rvert^p)^{1/p}$ on `diffSpace m`, real $p$ |
| `Profile`, `Mechanism` | Section 2, $\Delta_m^n$ and $\mathcal{A} : \Delta_m^n \to \Delta_m$ | [ ] | any function |
| `disutility p q` | Section 2, $d(p, q) = \lVert p - q\rVert$ | [ ] | |
| `IsParetoEfficientAt`, `ParetoEfficient` | Definition 1 | [ ] | weak for every voter, strict for one |
| `StrategyProof` | Definition 2 | [ ] | weak inequality; `Function.update P i r` is $(r, P_{-i})$ |
| `jointReport P S R` | Section 2, $(\hat{P}_S, P_{-S})$ | [ ] | `R` is a whole profile, read only on `S` |
| `WeaklyGroupStrategyProof` | Definition 3 | [ ] | for every `P`, nonempty `S` and `R`, some `i ∈ S` does not gain |
| `Unanimous` | Definition 4 | [ ] | |
| `Dictatorship` | Definition 5 | [ ] | `∃ D, ∀ P`: one dictator for all profiles |
| `Anonymous` | footnote 2 | [ ] | |
| `SingleMinded` | Definition 6 | [ ] | of a profile |
| `Proportional` | Definition 7 | [ ] | only at single-minded profiles |
| `SignProportional` | Definition 8 | [ ] | only at single-minded profiles; both inequalities strict |
| `SingleMindedPositiveShare` | Section 2.1, SMPS | [ ] | without the maximum, see "Open choices" |
| `family` | Section 2 | [ ] | `Inst := Environment`, `valid := Environment.Valid` |

## Statements

Every `Holds` is paired with a `Witness` for the same condition (`AGENTS.md`,
rule 2). "$m \ge 3$, $n \ge 2$, strictly convex" is the condition
`E.StrictlyConvex ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters`.

| Item | Source | Status | Notes |
|---|---|---|---|
| `Stmt_nonempty` | non-emptiness target | [ ] | for example $n = m = 1$ |
| `Stmt_memDiffSpaceIff`: the differences of divisions span the vectors with coordinate sum $0$ | Section 2; the dimension $m - 1$ in the proof of Lemma 1 | [ ] | |
| `Stmt_triangleEquality`: $\lVert x - z\rVert + \lVert z - y\rVert \ge \lVert x - y\rVert$, with equality iff $z \in [x, y]$ | Section 2, for strictly convex norms | [ ] | |
| `Stmt_lpStrictlyConvex`: for every $p > 1$ the $\ell_p$ norm is strictly convex | Section 3, before Corollary 1 | [ ] | with a witness for each $p$ |
| `Stmt_l1NotStrictlyConvex`: for $m \ge 3$ the $\ell_1$ norm is not | Section 1, "flat faces of the $\ell_1$ and $\ell_\infty$ unit spheres" | [ ] | $(\frac12, -\frac12, 0)$ and $(\frac12, 0, -\frac12)$ have norm $1$, and so has their midpoint. The source does not name $m \ge 3$ there; for $m = 2$ the domain of the norm is a line |
| `Stmt_implications` | Section 2.1: WGSP implies SP; Pareto efficiency implies unanimity; proportionality implies sign proportionality | [ ] | any norm |
| `Stmt_dictatorshipProperties` | Proposition 1, the "if" direction | [ ] | adds strategy-proofness (by Section 2.1) and Pareto efficiency (the dictator's only best division is her own), so that SP and Pareto efficiency are seen to be compatible |
| `Stmt_reportOutcome` | Lemma 2 | [ ] | the first sentence; the second is its iteration |
| `Stmt_twoVoterSegment` | Lemma 3 | [ ] | $n = 2$, $m \ge 2$; both orders of the two voters, which is the same since $[a, b] = [b, a]$ |
| `Stmt_dictatorshipIff` | Proposition 1 | [ ] | both directions |
| `Stmt_impossibility` | Theorem 1 | [ ] | for each environment, no mechanism |
| `Stmt_lpImpossibility` | Corollary 1 | [ ] | both versions, "sign proportionality (or proportionality)"; for each $p > 1$ |
| `Stmt_anonymousImpossibility` | Corollary 2 | [ ] | |
| `Stmt_groupImpossibility` | Corollary 3 | [ ] | all three versions |
| `Stmt_positiveShareImpossibility` | Corollary 4 | [ ] | |
| `Stmt_lpPositiveShareImpossibility` | Corollary 5 | [ ] | for each $p > 1$ |

Not targets: Lemmas 1 and 4, steps of the proof of Lemma 5, and Lemma 5, the
case $n = 2$ of Proposition 1. Table 1's rows for $\ell_1$ and $\ell_\infty$
are results of other papers, which [BXL27] does not prove.

## Open choices made by the Modeler

*   **The instance is the environment, not the mechanism.** "Theorem 1 holds
    for every fixed common strictly convex norm" (Section 3), and the norm is
    "known to the mechanism designer" (Section 2). So an impossibility is
    stated for each environment: no mechanism for this $n$, $m$ and norm.
*   **Strict convexity is a condition, not a standing assumption.** Section 2
    fixes any norm; the theorems then assume strict convexity, and so does
    each statement that needs it.
*   **The norm lives on the span of the differences, as Section 2 says**, not
    on $\mathbb{R}^m$. Footnote 1 and the $\ell_p$ results speak of the
    standard norms of $\mathbb{R}^m$; `IsLp` is their restriction.
*   **One norm for all voters.** Section 3 remarks that Theorem 1 "already
    applies to the subdomain where each voter has some strictly convex
    norm-induced preferences". Read literally that could mean a different norm
    for each voter; the model of Section 2 and the proofs have a common one,
    which the Setup follows.
*   **SMPS without a maximum.** $d(p_i, \mathcal{A}(P)) < \max_q d(p_i, q)$ is
    written "some $q$ has $d(p_i, \mathcal{A}(P)) < d(p_i, q)$". The maximum is
    attained, as $d(p_i, \cdot)$ is continuous on the compact $\Delta_m$, so
    the two are equivalent; a supremum in Lean would carry the value `0` in
    case of an unbounded set, which the reader would then have to exclude.
*   **A coalition's joint report is a whole profile `R`, read on `S` alone.**
*   **No strong group strategy-proofness.** Section 2.1 mentions that of another
    paper only to contrast it with Definition 3.
*   **No $\ell_\infty$ norm.** No result of [BXL27] is about it.
*   **Added to the source**: in `Stmt_dictatorshipProperties`, strategy-proofness
    and Pareto efficiency of a dictatorship; in `Stmt_l1NotStrictlyConvex`, the
    condition $m \ge 3$.

## Formulas that could not be read cleanly from the source

None. The text layer of the PDF drops the script letter $\mathcal{A}$ of the
mechanism; it was read on the rendered pages 3 and 4, with all definitions.

Reviewer: ____  Date: ____
