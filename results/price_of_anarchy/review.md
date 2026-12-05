# Review: `price_of_anarchy`

Reviewer run `20261205T022742Z-reviewer-claude-code-95ca`, round 2. Unit reviewed:
`domains/pollution_shapley/claims/price_of_anarchy.json` and
`lean/LoopGT/Domains/PollutionShapley/Claims/PriceOfAnarchy.lean`, with the proof
`Claims/PriceOfAnarchy/Proof.lean`. My own literature search, written before I read anything in
`results/price_of_anarchy/` but `claim.md`, is `review_literature.md`. It replaces the earlier
one, which I did not read before writing mine.

## Summary of the claim

The claim covers the model of Petrosjan and Zaccour (2003), Section 5 (sealed Setup
`pollution_shapley`), with `n` players. At the feedback Nash equilibrium in strategies constant
in the stock, which exists and is unique in that class, the players' total cost is at most
`r_n = n²/(2n-1)` times the grand coalition's minimal cost, in every subgame with `S, t ≥ 0`.
The bound is attained for every `n`, so the ratio is unbounded over the family. Under
`InteriorEmissions` the sharp bound is `q_n = (2n²-2n+1)/n² < 2`, also attained, and
`q_n < r_n` for `n ≥ 2`.

## Earlier required changes (round 1)

The claim unit and the proof have not changed since round 1. `git log` shows that the last
commit touching either is `a67355a`, the commit the first review read. Only the text changed
(commit `bcc3f09`).

1.  *Name the restriction to equilibria constant in the stock in the title; drop the
    unqualified uniqueness.* **Done.**
    *   The `title` of `result.json` and the headings of `claim.md` and `summary.md` now read
        "... at constant equilibria". The `claim` field and the statement of `summary.md` say
        "in strategies constant in the stock (unique in that class; stock-dependent feedback
        equilibria are not covered)".
    *   `claim.md`, Model, says that the equilibrium is unique among the strategies constant in
        the stock. It says that the Setup restricts [PZ03], Step 2, to this class, and that
        stock-dependent equilibria are not covered (open challenge
        `stock_dependent_feedback_equilibria`). It now presents the [BZ11] price of anarchy as
        restricted to that class.
    *   Uniqueness is backed by the calibration lemma `isConstantFNE_iff`
        (`Lemmas/Value.lean`), which I read.
2.  *Correct the false identity in the sketch.* **Done.** The sketch now gives
    `r_n D - N = (r_n - 1) x²/2 ≥ 0` for `x ≤ 1`. I checked each piece of the sketch by hand:
    *   on `[1, n]`, `(nx - (2n-1))²/(2(2n-1))`;
    *   on `x ≥ n`, an affine function increasing in `x` whose value at `x = n` is
        `(n-1)⁴/(2(2n-1))`;
    *   `q_n D - N = (n-1)²(x - n)/n`;
    *   `n⁴ - (2n-1)(2n²-2n+1) = (n-1)⁴`.

    All are right.

The round-1 suggestions were also taken up:
*   [PSZ17] is cited and discussed in `claim.md` and `summary.md`;
*   the sketch now says "attained at" every `x_i ∈ {0, 2 - 1/n}` with one positive;
*   [PZ03] has a `contains_result` use.

## Soundness

**Verification.**
*   I ran `python -m loopgt audit pollution_shapley` myself. Entry
    `LoopGT.PollutionShapley.PriceOfAnarchy.priceOfAnarchy`: `proved`, with axioms `propext`,
    `Classical.choice` and `Quot.sound`, no literature axioms, and no `vacuous` warning.
*   `freeze check`: frozen files OK.
*   The claim cites no certificates (`"certificates": []`) and the domain has no checker, so
    `verify` had nothing to check.
*   `grep` finds no `sorry`, `axiom` or `native_decide` in the claim's Lean files.
*   Trust level L1.

**Faithfulness.**
*   The statement is about the sealed Setup's `Game`, `family`, `IsConstantFNE`, `nashCost`
    and `coalitionValue Finset.univ`. `coalitionValue Finset.univ` does not depend on `eN`.
*   The claim-local definitions `anarchyBound`, `interiorAnarchyBound`, `nashTotalCost`,
    `AnarchyAbove` and `AttainsAnarchy` say what their docstrings say. `AttainsAnarchy` requires
    `F(I, S^0, 0) > 0`, so a ratio `0 = r · 0` cannot pass as attainment.
*   Each `Holds` (parts 1 and 3) stands beside a `Witness` of the same condition. The lower side
    is stated with `Witness` and `Exceeds` (`Core.lean`, which I read).
*   The reason given for `Holds` rather than `NeverExceeds` is right:
    *   the bound depends on `n`, and the audit wants each `NeverExceeds` as a top-level
        conjunct;
    *   the `Holds` form is stronger, since it covers every subgame, not only the initial state;
    *   it implies `NeverExceeds family (numPlayers = n) AnarchyAbove r_n` for each `n`.

**Correctness, independently.** Before reading the Researcher's evidence I derived the result
myself:
*   With constant emissions, `∫ e^{-ρs} S = S/(ρ+δ) + Σe/(ρ(ρ+δ))`. So `e^N_i = max(0, ē_i - a)`
    and `e^I_i = max(0, ē_i - n a)`, with `a = π/(γ(ρ+δ))`. The costs are the sketch's `N(x)`
    and `D(x)` per player, plus a common stock term.
*   I checked the one-variable maximisation. `N/D` on `[1, n]` peaks at `x = 2 - 1/n` with
    value `n²/(2n-1)`. On `x ≥ n` the ratio decreases, with value `q_n` at `x = n`.
*   I ran 200,000 random heterogeneous games with a positive stock against the primitive cost
    formula (`poa_check.py` in my run directory). None exceeds `r_n`.

The Lean proof does the same through `isConstantFNE_iff`, `coalitionValue_eq` and
`coalitionCost_const`. It proves the per-player inequalities by sums of squares in three cases.

**Honest labelling.**
*   The title, `claim.md`, `summary.md` and the `claim` field of `result.json` now name the
    restriction to constant equilibria wherever they state the bound. They name
    `InteriorEmissions` wherever `q_n` is stated.
*   They name the Setup's departures from the source: any `n`, and the equilibrium class.
*   The summary gives review level `draft` and Setup level `agent`, and presents nothing as
    final.
*   The known results the interior half follows from, (6), (7), (10) and (11) of [PZ03], are
    cited.
*   One minor inaccuracy, not a required change, is listed under Suggestions: the closing
    sentence of the Statement describes "the worst game" by `a ≤ ē_i < n a`.

**The Explorer's refutation report** (`review_refutation.md`, run
`20261205T022332Z-explorer-claude-code-4e61`). It says `REFUTATION: none`, and I found no
counterexample. I checked each instance it gives:
*   **`n = 1`, `ρ = δ = γ = 1`, `π = 2`, `ē_1 = 1`, `S^0 = 0`:** `a = 1`, `e^N = e^I = 0`,
    `N = C = 1/2`, ratio `1`. Right.
*   **Part 2 witness, `n = 2`, `ē = (3/2, 3/2)`, `S^0 = 0`:** the report writes `N = 4`, but
    that is a slip in its text. From the primitive formula, each player emits `1/2` and pays
    `1/2 · 1² + 2 · 1/(1 · 2) = 3/2`, so `N = 3`. Its own next step, "ratio … `= 4/3`", needs
    `N = 3`, since `4/(9/4) = 16/9`. With `C = 2 · (1/2)(3/2)² = 9/4`, the ratio is
    `4/3 = r_2`, as claimed. The slip touches only the report's prose, not the claim, and
    `evidence.md` gives `N = 3`.
*   **Witnesses `ē_i = 2 - 1/n` (part 2) and `ē_i = n` (part 4):** they give `r_n` and `q_n`
    exactly. I confirmed this for `n ≤ 8` in my own script.
*   **Symbolic identities:** they agree with mine and with the sketch.
*   **Floating-point optimal-control check:** it is L5 support only, and the Lean proof
    supersedes it.
*   **Its wording point:** "the worst game has `ē_i < n a`" fails for `n = 1`, whose witness
    has `ē_1 = a = n a`. That is right, but immaterial (`r_1 = 1`). See Suggestions.

**Source records.**
*   All three records are right (table below).
*   No record carries `improved_to` or `answered`, and none is missing. The claim does not say
    that it improves a bound printed in a source or answers a question a source poses. It
    computes a quantity that no source it cites gives, and says so.
*   The new `contains_result` use on [PZ03], at Section 5, (6) and (10), is right. Those closed
    forms give the interior ratio, which I checked against the text.
*   The `title` of `result.json` claims no more than the theorem proves.
*   Every source that `claim.md`, `summary.md`, `evidence.md` and the statement file cite has
    a record.

**Bookkeeping, not a required change.** `python -m loopgt status` reports that `runs.json` has no
entry for this round's research run `20261205T022137Z-researcher-claude-code-247c`. Agents do not
write `runs.json`; the pipeline records the run with this review.

## Significance

**Novelty.** By my own search (`review_literature.md`), the strongest baselines are:
*   **Interior case:** the closed forms (6) and (10) of [PZ03], which I read (Section 5.1 and
    5.2 of the local copy). From them `q_n` is a short computation over the region where they
    hold. The conclusion of [PZ03] speaks only of "the actual savings resulting from
    cooperation" and computes no ratio.
*   **Binding case (whole family):** no source I found states `n²/(2n-1)` or the unboundedness
    for this model, or for a static public-bad game with quadratic cost and box constraints.
*   **[BZ11]:** I read Table 1 of Section 6.2 myself. Its feedback PoA `N/√(2N-1)` is for a
    normalised flow-control game with quadratic state cost, a different model.
*   **[PSZ17]:** the closest work, an analytic PoA with bounds in a linear-state pollution game
    on an event tree. Only its abstract is readable, as in round 1.

**Meaningful.** Yes.
*   The worst games have moderate maximal emissions, `a ≤ ē_i < n a`, a region that a modeller
    of this game would meet.
*   The conclusion changes qualitatively. The source's interior picture caps the loss below a
    factor `2`, while the whole model allows about `n/2`.

**Standard argument.**
*   The state enters linearly, so equilibrium and optimum are constant pointwise clamps. This is
    the textbook property of linear-state games, and [PZ03] itself notes it after (7).
*   Both totals separate into per-player terms plus a common stock term.
*   The price of anarchy is then a one-variable maximisation of a ratio of piecewise
    quadratics.
*   The model is the source's own "simplified version of the model in Germain et al. (1998)"
    ([PZ03], Section 5), meant as an illustration.

**Grade: INCREMENTAL.**
*   **Interior half:** it fails criterion 6 ("a quantity computed from closed forms that the
    source prints, over a region that the Setup assumes, is a corollary"). It follows from
    [PZ03], (6) and (10).
*   **Binding half:** it is new (criterion 4: a first exact worst case, with no earlier
    baseline), but its gain is small. The standard linear-state reduction to a separable static
    game is followed by a one-variable maximisation.
*   **Strongest reason for a higher grade:** the `n/2` growth against `< 2` in the interior is a
    qualitative conclusion no source states. It matters to anyone who reads [PZ03]'s interior
    numbers as typical.
*   **Why it does not lift the grade:** the new content is a short computation of one more case
    of a known reduction, not a new argument. The result also holds only in the class of
    equilibria constant in the stock that the Setup fixes; over all stationary feedback
    equilibria the worst case is open.
*   **Strongest reason for KNOWN:** the computation is elementary. It fails because no source
    gives the value or the unboundedness. Criterion 6 counts a computation from printed closed
    forms only over the region the source treats, and the binding region lies outside it.

## Required changes

none

## Source checks

| Source | Read by me | Check |
|---|---|---|
| L. Petrosjan, G. Zaccour, *Time-consistent Shapley value allocation of pollution cost reduction*, JEDC 27(3) (2003) 381-398, doi:10.1016/S0165-1889(01)00053-7 | yes: title page, abstract, Section 5.1, 5.2 and the conclusion of the local copy `notes/sources/pz2003.pdf`; metadata against EconPapers (the download link is pii S0165-1889(01)00053-7, matching the DOI) | right. Authors, full names (Leon Petrosjan, Georges Zaccour, as the title page prints them), title, venue, volume, issue, pages, year and DOI agree. Role `model`, Section 5: right. `contains_result`, Section 5, (6) and (10): right, these are `F(I, S, t)` and `F_i(S, t)`, from which `q_n` follows. The note is right: no ratio of the two is computed. |
| T. Başar, Q. Zhu, *Prices of Anarchy, Information, and Cooperation in Differential Games*, Dyn. Games Appl. 1(1) (2011) 50-73, doi:10.1007/s13235-010-0002-3, arXiv:1103.2579 | partly: the arXiv abstract page and, in text extracted from the arXiv PDF v1, the abstract, the opening of Section 1 and Section 6.2 with Table 1; Sections 1 to 3.1 (Definition 2, the model (5)-(6)) through a fetch agent; journal data (vol. 1, issue 1, pp. 50-73, 2011) from the EconPapers/IDEAS and dblp listings | right. Authors, title, arXiv id, venue, volume, issue, pages and year agree; the arXiv page itself shows no journal reference. `read: full` with the note's account of a partial reading is acceptable, since the result uses only Definition 2. The note and `claim.md` give `N/√(2N-1)` from an agent's summary only; I confirm it is the feedback PoA of the normalised flow-control game, Table 1, Section 6.2. Empty `uses`: right. |
| E. Parilina, A. Sedakov, G. Zaccour, *Price of anarchy in a linear-state stochastic dynamic game*, EJOR 258(2) (2017) 790-800, doi:10.1016/j.ejor.2016.09.025 | abstract only: IDEAS record and the GERAD page of Cahier G-2016-15 | right. Authors, title, venue, volume, issue, pages, year and DOI agree with IDEAS and the GERAD page. The DOI redirects to Elsevier pii S0377221716307779, an EJOR pii. `read: abstract`, empty `uses`, note: right. |

## Suggestions

*   The closing sentence of the Statement in `claim.md`, "The worst game is one in which ...
    `ē_i < n a`", is imprecise twice over:
    *   for `n = 1` the region `a ≤ ē_i < n a` is empty, and the witness has `ē_1 = a`;
    *   the maximisers also allow players with `ē_i = 0`.

    "For `n ≥ 2`, the worst games are those in which ..." with the sketch's description of the
    maximisers would be exact.
*   `claim.md` and the note on [BZ11] can now state the flow-control value `N/√(2N-1)` from the
    text, Table 1 of Section 6.2, rather than from an agent's summary.
*   A stronger claim: the worst case of the ratio over all stationary feedback equilibria. It
    waits on the open challenge `stock_dependent_feedback_equilibria`. Linear-state games often
    also have nonlinear Markov equilibria, and these may be worse.
*   A version with heterogeneous `γ_i` or damages `π_i` would show whether `n²/(2n-1)` is a
    feature of the symmetric illustration or survives in the general model of [PZ03],
    Section 2. That would need its own Setup.

## Unverified sources

*   E. Parilina, A. Sedakov, G. Zaccour, *Price of anarchy in a linear-state stochastic dynamic
    game*, European Journal of Operational Research 258(2) (2017) 790-800,
    https://doi.org/10.1016/j.ejor.2016.09.025.
    *   Read: the abstract on IDEAS, and the GERAD page of its working paper, Cahier G-2016-15,
        *Price of anarchy in a dynamic game of environmental management* (March 2016), which
        links no PDF. The publisher's text is paywalled.
    *   It might give a closed form of the price of anarchy of a linear-state emission game as a
        function of `n`. The interior value `q_n` could then be a special case of it, which
        would leave the grade INCREMENTAL.
    *   It might also treat binding emission bounds and give `n²/(2n-1)` or the unboundedness.
        That would lower the grade to KNOWN.
    *   My confidence that it does not: moderate. Its abstract describes an analytically derived
        PoA with parameter bounds and a sensitivity analysis, in a discrete-time model on an
        event tree, with nothing about bounds on emissions. It cannot affect the verdict.

## Source records

none

## Decision

The claim is verified at L1, faithful to the sealed Setup, and true:
*   I derived the bound and its witnesses myself;
*   I confirmed every instance of the refutation report, which holds no counterexample;
*   both required changes of round 1 are done, and nothing else in the text claims more than the
    theorem proves.

**Strongest reason to reject that I considered.** The Setup fixes the equilibrium class, so the
"price of anarchy" of the title is not the worst case over all feedback equilibria that [BZ11]
defines. It fails as a reason to reject: the title, the statement and every summary now say "at
constant equilibria", and say that stock-dependent equilibria are not covered.

**Grade: INCREMENTAL.**
*   The interior half is a corollary of [PZ03], (6) and (10) (criterion 6).
*   The binding half is new, but its gain is small: the standard linear-state reduction followed
    by a one-variable maximisation.

SIGNIFICANCE: INCREMENTAL
VERDICT: APPROVE
