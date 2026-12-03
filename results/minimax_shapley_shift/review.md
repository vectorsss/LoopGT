# Review: `minimax_shapley_shift` (pollution_shapley)

Reviewer run `20261203T024215Z-reviewer-claude-code-4b53`, first round. My literature search,
written before I read the Researcher's files, is `review_literature.md`.

## Summary of the claim

In every valid game of the sealed Setup (the model of [PZ03], Section 5, any `n ≥ 1`, no
interiority assumption), with `a = π/(γ(ρ+δ))` and `m_j = min(ē_j, a)`, the Shapley value on the
von Neumann-Morgenstern characteristic function of the sealed challenge
`minimax_characteristic_function` equals the Shapley value of [PZ03] plus the constant
`s_i = π/(2ρ(ρ+δ)) (Σ_j m_j - n m_i)`. The IDPs differ by `ρ s_i`, and the two Shapley values
coincide iff every `ē_i ≥ a` or all `ē_i` are equal. A witness game has `s ≠ 0`.

## Soundness

### Verification

*   `python -m loopgt audit pollution_shapley`, run by me: all 10 targets `proved`, among them
    `LoopGT.PollutionShapley.MinimaxShapleyShift.minimaxShapleyShift`, with the axioms
    `propext`, `Classical.choice` and `Quot.sound` only, and no literature axioms. The audit marks the unit `draft`,
    as it must be before sealing.
*   The claim has no certificates and the domain has no checker, so `loopgt verify` has nothing
    to check.
*   `python -m loopgt freeze check`: frozen files OK.
*   I also checked parts 1 and 3 myself on the witness game and on 200 random games with
    `n ≤ 4`, in exact rationals. The script restricts both sides to constant profiles and finds
    the outsiders' worst reply by grid search (`runs/<this run>/scratch/check.py`). It
    reproduces `s = (1/8, -1/8)` for `n = 2`, `ρ = δ = γ = π = 1`, `ē = (0, 1)`. This is only a
    sanity check; the Lean proof is what counts.

### Faithfulness

*   The statement is
    `Witness family (∃ i, s_i ≠ 0) ∧ Witness family True ∧ Holds family True (…)` over the
    Setup's `family`. It meets rule 2: the `Holds` part has its `Witness` beside it.
*   `minimaxShapley` repeats the factorial formula of the Setup's `Game.shapley` exactly, with
    `minimaxCharFun` of the sealed challenge in place of `Game.charFun`.
*   `minimaxIdp` repeats `Game.idp` exactly, with `derivWithin` on `Set.Ici 0` and the same
    `coopStock`.
*   `minimaxCharFun` is the reviewed inf-sup definition and is imported, not redefined.
*   `nashThreshold`, `nashAbatement` and `shapleyShift` are explicit formulas that match the
    English statement.
*   The equilibrium quantifier is honest: the claim proves that a constant FNE exists in every
    valid game and states the conclusions for every such `eN`.
*   Part 3's condition is right. All `s_i` vanish iff all `m_i` are equal. That holds iff every
    `m_i = a`, or some `m_i = ē_i < a`, which forces every `ē_j = ē_i`.

### Honest labelling

*   The title, the statement in `claim.md`, `summary.md` and the `claim` field of `result.json`
    say what the Lean statement proves.
*   No interiority assumption is used, and `claim.md` says so in its first paragraph.
*   Trust level L1 matches the audit.
*   The sign reading is right: `s_i > 0`, more cost under `v^M`, iff `m_i` is below the average.
*   The description of [GMG20] is right. I checked it against the arXiv text: Proposition 4.4
    gives `Sh^α = Sh^δ`, and (20)-(21) give `V^δ - V^α = (1/3) D_S D_{N∖S} (T-t)³`.
*   Section 4.2 of [PZ03] (I read it in `notes/sources/pz2003.pdf`) does discuss the
    von Neumann-Morgenstern option, "which gives the minimum guaranteed cost", and sets it aside.
*   Two sentences in the Baseline paragraph of `claim.md` are loose but claim no more than is
    proved (Suggestion 1).

### Source records

See **Source checks**. Both records are right. One text that `evidence.md` cites has no record
(Required change 1).

### What the result does with its sources

*   The claim improves no bound of a source and answers no question that a source poses. Q11 is
    a question of the repository; [PZ03] sets the von Neumann-Morgenstern option aside and asks
    nothing about it.
*   So no `improved_to` or `answered` is due. The `model` use of [PZ03] is right.
*   [GMG20] has `uses: []` and is cited for contrast, which is right.

### The Explorer's refutation attempt (`review_refutation.md`)

*   It reports no counterexample. Its reading of the statement matches mine, including the
    widest reading of "all `S`, `t`" (negative values allowed) and of `eI` (not required to be
    admissible). Neither breaks the proof, which the audit confirms.
*   I checked both instances it gives:
    *   `n = 1`, `ē = (0)`: `m = (0)`, `s = (0)`, and part 3's condition holds trivially.
    *   `n = 2`, `ρ = δ = γ = π = 1`, `ē = (0, 1)`: `a = 1/2`, `m = (0, 1/2)`, and
        `s_1 = (1/4)(1/2 - 0) = 1/8`, `s_2 = (1/4)(1/2 - 1) = -1/8`. My exact script finds the
        same.
*   Its process note says it opened `evidence.md` and `result.json` against the refutation
    protocol. Its scripts do not use the claim's closed forms, and the Lean proof settles
    correctness anyway, so I give the lapse no weight.

## Significance

*   **Novelty (criterion 4).** I found no source that computes the Shapley value on the
    von Neumann-Morgenstern characteristic function in [PZ03]'s model, nor a closed form for the
    gap between the two Shapley values when a bound binds.
    *   The nearest result, [GMG20], Proposition 4.4, gets equality in a different model (no
        absorption, no discounting, finite horizon) with nonbinding controls.
    *   Gromova and Plekhanova (2015) compute the Shapley values on the maxmin and Nash-outsider
        characteristic functions numerically in a two-player model with absorption and a binding
        lower bound, and find them close but different. Their damages differ across players,
        and they give no closed form or general statement.
    *   So the result is new. It is not one of the rubric's stronger forms: no weaker condition,
        no tighter bound, no refutation of a published statement, no answer to a question the
        literature poses (the source dismisses the option on modelling grounds).
*   **Meaningful (criterion 5), only in part.**
    *   Where every Nash emission is unconstrained (`ē_i ≥ a`), which covers [PZ03]'s own
        setting, the result is that nothing changes.
    *   The nonzero shift needs a player whose maximal emission `ē_i` is below its Nash
        abatement `π/(γ(ρ+δ))`, so that it emits nothing at the Nash equilibrium. That corner is
        legitimate in the Setup, but a modeller would rarely calibrate to it.
*   **Standard argument (criterion 6).** The proof has three steps:
    *   minimise the flow cost pointwise;
    *   observe that the outsiders' worst reply is their maximal emission;
    *   apply the standard Shapley value of a pairwise-transfer game `Σ_{i∈K} Σ_{j∉K} c_ij`,
        which is `½ Σ_j (c_ij - c_ji)`. [GMG20]'s pairing proof of Proposition 4.4 is the same
        argument for a symmetric `c`.

    The closed forms with binding bounds are not printed by [PZ03], so this is not a corollary
    of printed formulas. It is still a short computation with a modest conclusion: the change is
    a constant transfer from low to high Nash abaters.

**Grade: INCREMENTAL.** The claim is new, but criterion 5 fails in part and the gain is small.
Against the baseline of [GMG20], Proposition 4.4, and the standard Shapley formula for pairwise
transfers, the claim adds the explicit shift in a corner where a player's Nash emission is cut
off at zero. In the interior case it gives the expected equality.

Strongest reason for `KNOWN` that I considered: the result is the standard pairwise-transfer
Shapley computation applied to linear-state closed forms. It fails because no source prints the
von Neumann-Morgenstern characteristic function of this model, nor the Nash-based one with
binding bounds. The asymmetric outcome also runs against what [GMG20]'s equality would suggest,
so the conclusion is not a restatement of a known one.

## Required changes

1.  [wording] Add a source record for Marova, Gromova, Barsuk and Shagushina (2020), which
    `evidence.md` cites.
    `evidence.md`, "Literature searches", cites E. Marova, E. Gromova, P. Barsuk and
    A. Shagushina, *On the effect of the absorption coefficient in a differential game of
    pollution control*, Mathematics 8(6) (2020) 961, https://doi.org/10.3390/math8060961, and
    describes its content. Under `docs/source_records.md` a source that `evidence.md` cites
    needs a record in `sources.json`, and it has none.
    Done when: `results/minimax_shapley_shift/sources.json` has a record of this paper with
    these authors, title, venue, year and DOI, `uses: []` (or a correct use), and a `read`
    value and note that say how far it was read; `python -m loopgt status` accepts the file.

## Source checks

| Source | Text read | Check |
|---|---|---|
| [PZ03] Petrosjan, Zaccour, JEDC 27(3) (2003) 381-398, DOI 10.1016/S0165-1889(01)00053-7 | yes, Section 4.2 and the model, in `notes/sources/pz2003.pdf`; bibliographic data checked on Crossref | right |
| [GMG20] Gromova, Marova, Gromov, J. Dynamics and Games 7(2) (2020) 105-122, DOI 10.3934/jdg.2020007, arXiv:1907.07528 | yes, the arXiv version (ar5iv HTML), Sections 1-4 and the appendices; journal data checked on Crossref | right; the note's description of the model, of (15) and of Proposition 4.4 matches the text |

## Suggestions

1.  Tighten the Baseline paragraph of `claim.md`, which is looser than the Statement section.
    *   "Equality holds when every Nash emission is interior (`ē_i ≥ a`)": at `ē_i = a` the Nash
        emission is `0`, on the bound. Say "when no bound cuts off a Nash emission".
    *   "Fails as soon as some but not every player has a binding Nash emission bound, unless
        all `ē_i` are equal": this leaves out the case in which every player's bound binds with
        unequal `ē_i` (for example `ē = (0, 1/10)` with `a = 1/2`), where the values also
        differ, and the "unless" clause is vacuous there. The exact condition is part 3.
2.  Cite and discuss E. Gromova and K. Plekhanova, *A differential game of pollution control with
    participation of developed and developing countries*, Contributions to Game Theory and
    Management 8 (2015) 64-83. It compares the Shapley values on the maxmin, Nash-outsider and
    Petrosyan-Gromova characteristic functions, numerically, in a two-player model with
    absorption and a binding lower bound on emissions, and finds them different. It is the
    closest prior instance of the claim's qualitative message. The sentence "No source treats
    [PZ03]'s model with a binding emission bound" stays true, since that model is not [PZ03]'s.
3.  A stronger claim the same computation nearly gives: `v^M(K) - v(K) = c |K| Σ_{j∉K} m_j`
    bears on the convexity question of the sealed challenge `minimax_characteristic_function`.
    The difference game is a sum of pairwise terms, so its convexity can be checked directly,
    and it might settle that challenge as a solution.

## Unverified sources

*   G. Zaccour, *Computation of characteristic function values for linear-state differential
    games*, Journal of Optimization Theory and Applications 117(1) (2003) 183-194,
    https://doi.org/10.1023/A:1023612725533.
    *   Read: the abstract only (GERAD G-2002-19). It shows that in linear-state games
        "characteristic functions coincide under two different definitions of the strategic
        strength of coalitions", with an environmental example.
    *   If the two definitions were the von Neumann-Morgenstern and the Nash-outsider ones, the
        interior half of the claim would be in it. I expect they are the α and β (maxmin and
        minmax) functions or the γ and δ ones, which would not touch the claim. The grade
        depends on this only through the interior case. Confidence that it does not change the
        grade: high.
*   E. Gromova and K. Plekhanova, *A differential game of pollution control with participation
    of developed and developing countries*, Contributions to Game Theory and Management 8 (2015)
    64-83.
    *   Read: the text as OCR on cyberleninka, with garbled formulas. Figures 4-9, which compare
        the Shapley values, I did not see.
    *   A closed form of the gap between the Shapley values with a binding bound would lower
        novelty. The text says the Shapley values "are not shown" analytically, so confidence
        that it does not change the grade: high.

## Source records

```json
[
  {"authors": ["G. Zaccour"],
   "title": "Computation of Characteristic Function Values for Linear-State Differential Games",
   "venue": "Journal of Optimization Theory and Applications 117(1), pages 183-194",
   "year": 2003, "doi": "10.1023/A:1023612725533", "arxiv": null,
   "links": ["https://gerad.ca/en/papers/G-2002-19", "https://doi.org/10.1023/A:1023612725533"],
   "read": "abstract",
   "note": "Abstract of the GERAD working paper G-2002-19 read; says two definitions of the characteristic function coincide in linear-state games, without naming them in the abstract.",
   "uses": []},
  {"authors": ["E. Gromova", "K. Plekhanova"],
   "title": "A Differential Game of Pollution Control with Participation of Developed and Developing Countries",
   "venue": "Contributions to Game Theory and Management 8, pages 64-83",
   "year": 2015, "doi": null, "arxiv": null,
   "links": ["https://cyberleninka.ru/article/n/a-di-erential-game-of-pollution-control-with-participation-of-developed-and-developing-countries"],
   "read": "quoted",
   "note": "OCR text read, formulas partly garbled, figures not seen; compares Shapley values on maxmin, Nash-outsider and Petrosyan-Gromova characteristic functions numerically, two players, absorption, binding lower bound.",
   "uses": []}
]
```

## Decision

Sound, verified at L1 and faithful to the sealed Setup and the sealed challenge. The only gap is
a missing source record, which the Researcher can add in one commit. With it the claim would be
approved and graded INCREMENTAL.

SIGNIFICANCE: INCREMENTAL
VERDICT: REVISE
