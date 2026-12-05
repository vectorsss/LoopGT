# Review: `minimax_shapley_shift` (pollution_shapley)

Reviewer run `20261203T224945Z-reviewer-claude-code-d9c7`, round 2. My literature search, written
before I read anything in this directory but `claim.md`, is `review_literature.md`. It replaces
the file of round 1. I wrote it before reading the old one, and before opening
`domains/pollution_shapley/frontier.md`, which I did not need.

## Summary of the claim

The claim is about every valid game of the sealed Setup: the model of [PZ03], Section 5, any
`n ≥ 1`, with no interiority assumption. Let `a = π/(γ(ρ+δ))` and `m_j = min(ē_j, a)`. Then:

*   the Shapley value on the von Neumann-Morgenstern characteristic function (`minimaxCharFun`,
    sealed challenge `minimax_characteristic_function`) equals [PZ03]'s Shapley value plus the
    constant `s_i = π/(2ρ(ρ+δ)) (Σ_j m_j - n m_i)`;
*   the IDPs differ by `ρ s_i`;
*   the two Shapley values agree iff every `ē_i ≥ a` or all `ē_i` are equal;
*   a witness game has `s ≠ 0`.

In round 2 the Lean files did not change. `claim.md`, `evidence.md`, `summary.md`,
`sources.json` and `result.json` changed (`git diff 520a2d6 14c7fc9`).

## The required change of round 1

1.  [wording] Source record for Marova, Gromova, Barsuk and Shagushina (2020). **Done.**
    *   `sources.json` now has the record.
    *   I checked its authors, title, venue (Mathematics 8(6), 961), year and DOI against the
        Crossref record of `10.3390/math8060961`. They are right.
    *   `uses: []` is right: `claim.md` does not cite the paper, and `evidence.md` names it only
        as related work.
    *   `read: abstract` says honestly how far round 2 read it. The paper is in
        `unverified_sources`.
    *   `python -m loopgt status` accepts `sources.json`. Its only complaint is that `runs.json`
        has no entry for the research run of round 2. The pipeline writes that entry with the
        review commit, and no agent may, so it is not a required change.

The suggestions of round 1 were not required. 1 and 2 were taken, and I check their text under
Honest labelling. 3 was declined, rightly: a convexity result would be a solution of the
challenge, not part of this claim.

## Soundness

### Verification

*   I ran `python -m loopgt audit pollution_shapley`. All targets are `proved`, among them
    `LoopGT.PollutionShapley.MinimaxShapleyShift.minimaxShapleyShift`. Its axioms are
    `propext`, `Classical.choice` and `Quot.sound` only, with no literature axioms. The unit is
    `draft`, as it must be before sealing.
*   The claim has no certificates and the domain has no checker, so `python -m loopgt verify`
    has nothing to check.
*   `python -m loopgt freeze check`: frozen files OK.
*   The statement file and the proof folder have no `sorry`, `native_decide`, `axiom`,
    `set_option` or `#` command (the `#` lines are Markdown headings in docstrings).
*   As a sanity check only (the Lean proof is what counts), I recomputed parts 1 and 3 in
    exact rationals with a script of my own, `runs/<this run>/scratch/check.py`. It differs
    from the Researcher's script in `evidence.md` in two ways:
    *   it finds the members' optimum by grid search, with the claimed optimum added to the
        grid;
    *   it finds the outsiders' worst reply by grid search over `[0, ē_j]`, instead of
        assuming it is `ē_j`.

    It reproduces `s = (1/8, -1/8)` on the witness. On 60 random games (`n ≤ 3`, negative
    stocks included, `ē_i` often `0`, `a/3`, `a` or `2a`), part 1 and the "if and only if" of
    part 3 have no failure.

### Faithfulness

*   The statement is
    `Witness family (∃ i, s_i ≠ 0) ∧ Witness family True ∧ Holds family True (…)` over the
    Setup's `family`. The `Holds` part has its `Witness` beside it, as rule 2 requires.
*   `minimaxShapley` copies the factorial formula of `Game.shapley` exactly, with
    `minimaxCharFun` in place of `Game.charFun`.
*   `minimaxIdp` copies `Game.idp` exactly: the same `coopStock`, and `derivWithin` on
    `Set.Ici 0`.
*   `minimaxCharFun` is imported from the sealed challenge (recorded in `sealed.lock`), not
    redefined. It gives a singleton its guaranteed cost, as the claim says.
*   The equilibrium quantifier is honest. The claim proves that a constant FNE exists in every
    valid game, and states the conclusions for every such `eN`.
*   The condition `ē_i ≥ a` of part 3 is weaker than `InteriorEmissions` (`ē_i ≥ n a`), as
    `claim.md` says.
*   Part 3's condition is right:
    *   all `s_i` vanish iff all `m_i` are equal;
    *   that holds iff every `m_i = a`, or some `m_i = ē_i < a`, which forces `ē_j = ē_i` for
        every `j`.

### Honest labelling

*   The title in `result.json`, the Statement of `claim.md`, `summary.md` and the `claim`
    field all say what the Lean statement proves. The first paragraph of `claim.md` says that
    no interiority assumption is used.
*   Trust level L1 matches the audit.
*   The sign reading is right: `s_i > 0` (more cost under `v^M`) iff `m_i` is below the
    average.
*   The Baseline paragraph now states the exact condition of failure (round 1, Suggestion 1).
*   I checked the description of [GMG20] against the arXiv text (Section 4.1, (15), (20), (21),
    Proposition 4.4 and its proof in Appendix 2). It is right: Proposition 4.4 gives
    `Sh^α = Sh^δ`, and (20)-(21) give `V^δ - V^α = (1/3) D_S D_{N∖S} (T-t)³`.
*   I checked [PZ03], Section 4.2 (`notes/sources/pz2003.pdf`). It names the
    von Neumann-Morgenstern option, "which gives the minimum guaranteed cost", and sets it
    aside as not suited to the setting. `claim.md` says no more than that.
*   [GP15]. `claim.md` describes it at second hand, attributed to the review of round 1. This
    round I read its text (Sections 1 and 2, PDF from gametheory.spbu.ru, text extracted; the
    plots are images I did not see). The description is right:
    *   two players and the Masoudi-Zaccour model with absorption `δ`;
    *   Shapley values on the maxmin (14), Nash-outsider (15) and Petrosyan-Gromova (16)
        characteristic functions, computed "but … not shown";
    *   compared only by plots, described as "very similar" with (15) largest and (16)
        smallest, so different;
    *   the developing country's control reaches the lower bound `0` (Section 2.1, (8) and
        (13)), a binding lower bound;
    *   no closed form and no general statement.

    So the attribution is now more cautious than it needs to be, but it claims nothing wrong
    (Suggestion 1).

### Source records

See **Source checks**. Every record is right. Every source that `claim.md`, `evidence.md` and
`summary.md` cite has a record.

### What the result does with its sources

*   The claim improves no bound of a source and answers no question that a source poses.
    *   Q11 is a question of the repository, not of a paper.
    *   [PZ03] sets the von Neumann-Morgenstern option aside on modelling grounds and asks
        nothing about it.
*   So no `improved_to` or `answered` is due, and none is missing.
*   The `model` use of [PZ03] is right. Every other record has `uses: []`, which fits its role
    as related work.

### The Explorer's refutation attempt (`review_refutation.md`)

*   The report finds no counterexample (`HYPOTHESES: satisfied`, `REFUTATION: none`). Its
    reading of the statement is mine:
    *   "all `S`, `t`" includes negative values;
    *   `eI` need not be admissible;
    *   "for every such `eN`" is universal.
*   I checked its instances myself.
    *   **The witness**, `n = 2`, `ρ = δ = γ = π = 1`, `ē = (0, 1)`, `S = 0`.
        *   My script gives `(v({0}), v({1}), v(I)) = (1/4, 3/8, 1/2)` and
            `(v^M({0}), v^M({1}), v^M(I)) = (1/2, 3/8, 1/2)`, so
            `φ = (3/16, 5/16)`, `φ^M = (5/16, 3/16)` and `φ^M - φ = (1/8, -1/8) = s`.
        *   By hand, with the players numbered `0, 1` as in the report: the outsider of
            `{1}`, player `0`, emits `ē_0 = 0` in `v^M` and `e^N_0 = 0` in `v`, so
            `v^M({1}) = v({1}) = 1/8 + 1/4 = 3/8`.
        *   The report writes `v^M({1}) = 1/8`. That is a typo for `3/8`: its own `φ^M`
            follows only from `3/8`, since `φ^M_0 = (1/2 - v^M({1}) + 1/2)/2 = 5/16`.
        *   The typo does not touch the conclusion, which I confirm.
    *   **`n = 1`, `ē = (0)`**: `s = 0`, and part 3 holds trivially. Confirmed.
    *   **(E)**: `eN_i = max(0, ē_i - a)` is a constant FNE, the unique pointwise minimiser.
        The Lean proof covers this, and the uniqueness the report tests is not needed: the
        statement quantifies over every constant FNE, and the proof handles each one.
    *   **Its random exact runs and floating-point path runs.** I did not rerun them. My own
        independent script covers the same ground, part 1 and the "if and only if" of
        part 3, and agrees.
    *   **Its argument for part 2.** A constant shift leaves `derivWithin` unchanged. This
        is right, and the audit proves it.
*   No counterexample, so nothing rules out APPROVE.

## Significance

*   **Novelty (criterion 4).** By my search, no source computes the Shapley value on the
    von Neumann-Morgenstern characteristic function in [PZ03]'s model, nor gives a closed form,
    in any model, for the gap between the α and δ Shapley values when a bound binds.
    *   The strongest baseline is [GMG20], Proposition 4.4: equality of the two Shapley values
        in a linear-state pollution game with no absorption, no discount, a finite horizon and
        controls kept interior by (15).
    *   [GP15] is a numerical instance in which the values differ, in another model with a
        binding bound.
    *   The claim is new. It is not one of the rubric's stronger forms: no weaker condition,
        no tighter bound, no refutation of a published statement, and no answer to a question
        that the literature poses.
*   **Meaningful (criterion 5): only in part.**
    *   Where no bound cuts off a Nash emission (`ē_i ≥ a`, which covers [PZ03]'s own
        closed-form region), the result is that nothing changes. That is the analogue of
        [GMG20]'s equality.
    *   A nonzero shift needs a player that emits nothing at the Nash equilibrium
        (`ē_i < a`). That is legitimate in the Setup, but a corner a modeller rarely
        calibrates to.
*   **Standard argument (criterion 6): close to failing, but it does not fail.**
    *   The proof has three steps:
        *   the cost is affine in the stock and the flow cost is minimised pointwise;
        *   the outsiders' worst reply is their maximal emission, independent of the members;
        *   the Shapley value of a pairwise game `Σ_{i∈K} Σ_{j∉K} c_ij` is
            `½ Σ_j (c_ij - c_ji)`.
    *   [GMG20]'s pairing proof is the same argument for a symmetric `c`.
    *   The rubric's corollary clause does not apply. [PZ03] prints no von Neumann-Morgenstern
        values, and prints its Nash-based closed forms only for interior emissions, while the
        claim covers the binding region that [PZ03]'s formulas leave out.

**Grade: INCREMENTAL.** The criterion that fails, in part, is 5, and the gain is small against
the baseline of [GMG20], Proposition 4.4, and the standard Shapley formula for pairwise games.
In the interior case the claim gives the expected equality. Its new content is the explicit
constant transfer from low to high Nash abaters in the corner where some Nash emission is cut
off at zero, and the exact condition for it.

**Strongest reason for `KNOWN` that I considered.** The claim is [GMG20]'s pairing argument
with an asymmetric `c`. It fails for three reasons:
*   no source prints either characteristic function of [PZ03]'s model in the binding region;
*   the asymmetric outcome reverses the conclusion that [GMG20]'s equality suggests, at
    instances the Setup allows;
*   the exact "if and only if" is not in any source I read.

**Strongest reason to reject that I considered.** A misreading of `minimaxCharFun`: the
outsiders' supremum might be taken over non-admissible paths, or the members' infimum over
paths that depend on the outsiders' choice. Neither happens. `worstCost` takes the supremum
over admissible profiles that agree with the members' paths, and `minimaxCharFun` takes the
infimum of that over admissible member paths: the inf-sup of [PZ03], Section 4.2. My script
also searches the outsiders' replies instead of assuming `ē_j`, and agrees. The audit proves
the statement as written.

## Required changes

none

## Source checks

| Source | Text read | Check |
|---|---|---|
| [PZ03] Petrosjan, Zaccour, JEDC 27(3) (2003) 381-398, DOI 10.1016/S0165-1889(01)00053-7 | yes, the published PDF in `notes/sources/pz2003.pdf` (title page, Section 4.2); bibliographic data checked on Crossref | right |
| [GMG20] Gromova, Marova, Gromov, J. Dynamics and Games 7(2) (2020) 105-122, DOI 10.3934/jdg.2020007, arXiv:1907.07528 | yes, arXiv v1 PDF in full (text extracted); journal data checked on Crossref | right; the note's account of the model, (15) and Proposition 4.4 matches the text |
| Zaccour, JOTA 117(1) (2003) 183-194, DOI 10.1023/A:1023612725533 | no, the abstract only (GERAD G-2002-19 and RePEc pages) | right as far as the abstract and the RePEc data go |
| [GP15] Gromova, Plekhanova, Contributions to Game Theory and Management 8 (2015) 64-83 | yes, the text in full from the PDF at gametheory.spbu.ru (also listed on mathnet.ru, cgtm258); the plots are images, not seen | right; the cyberleninka link refused my fetch, but the record's data match the text (Suggestion 2) |
| Marova, Gromova, Barsuk, Shagushina, Mathematics 8(6) (2020) 961, DOI 10.3390/math8060961 | no, metadata and abstract only (Crossref, RePEc, SPbU portal); mdpi.com refuses automated fetches | right |

## Suggestions

1.  Now that the text of [GP15] has been read (above), the Baseline of `claim.md` and the "Why it
    matters" paragraph of `summary.md` could state its content directly instead of "reported, by
    the first review".
2.  Add `https://gametheory.spbu.ru/article/view/13450` and
    `https://www.mathnet.ru/eng/cgtm258` to the links of the [GP15] record. Both lead to the
    text, unlike cyberleninka, which answers with a browser check. Then update the note and
    `read` to say the text was read.
3.  As in round 1: the difference game `v^M - v = (π/(ρ(ρ+δ))) |K| Σ_{j∉K} m_j` bears on the
    convexity question of the sealed challenge `minimax_characteristic_function`. That
    belongs in a solution of its own (Solver role), not in this claim.

## Unverified sources

*   G. Zaccour, *Computation of characteristic function values for linear-state differential games*, Journal of Optimization Theory and Applications 117(1) (2003) 183-194, https://doi.org/10.1023/A:1023612725533.
    *   Read: the abstract only (GERAD G-2002-19, RePEc). It says that "characteristic
        functions coincide under two different definitions of the strategic strength of
        coalitions" in linear-state games, without naming the two.
    *   If they were the von Neumann-Morgenstern and the Nash-outsider ones, the claim would
        contradict it in its own model: on the witness, with the players numbered `0, 1`, `v^M({0}) = 1/2 ≠ 1/4 = v({0})`.
        With emission bounds the maxmin function is never the Nash-outsider one, since the
        outsiders emit `ē_j`, not `e_j^N`. So the two definitions are almost certainly
        [PZ03]'s third option (Nash between the coalition and individual outsiders, γ) and its
        own (δ), which coincide when strategies are dominant. Neither touches this claim.
    *   Confidence that it does not change the verdict or the grade: high.
*   E. Marova, E. Gromova, P. Barsuk and A. Shagushina, *On the effect of the absorption coefficient in a differential game of pollution control*, Mathematics 8(6) (2020) 961, https://doi.org/10.3390/math8060961.
    *   Read: metadata and abstract only. It is an n-player pollution game with a prescribed
        duration and an absorption coefficient, and compares several characteristic
        functions.
    *   It may hold the analogue of [GMG20], Proposition 4.4, with absorption. By the record's
        note (round 1 read about half of it through a fetch agent) its controls are kept
        interior. Equality of the Shapley values there would be the interior half of the
        claim in a different, finite-horizon, undiscounted model, and would not change the
        grade.
    *   A closed form of the gap with binding bounds would lower novelty toward `KNOWN`. I
        think that unlikely, given the interior conditions and the series it belongs to.
        Confidence that it does not change the grade: moderately high.

## Source records

none

## Decision

The claim is sound:
*   verified at L1;
*   faithful to the sealed Setup and to the sealed challenge's characteristic function;
*   honestly labelled, with every source record right.

The required change of round 1 is done. The Explorer's report holds no counterexample, and its
instances check out, up to one typo in a characteristic-function value. The grade stays
INCREMENTAL: the claim is new, but outside the corner where a Nash emission is cut off at zero
it reproduces the known equality, and the argument is a short standard computation.

SIGNIFICANCE: INCREMENTAL
VERDICT: APPROVE
