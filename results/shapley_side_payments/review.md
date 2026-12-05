# Review: `shapley_side_payments`

Reviewer run `20261205T033114Z-reviewer-claude-code-2c54`, round 2. Unit reviewed:
`domains/pollution_shapley/claims/shapley_side_payments.json` and
`lean/LoopGT/Domains/PollutionShapley/Claims/ShapleySidePayments.lean`, as of commit `6e00bcc`.

Order of work: I read `claim.md` and the claim unit first. I then did my own literature search
and wrote `review_literature.md`. Only after that did I read the rest of
`results/shapley_side_payments/`: the round-1 review, `response.md`, `evidence.md`, the records,
and the Explorer's `review_refutation.md` of this round. I did not open
`domains/pollution_shapley/frontier.md`. Nobody was watching the run, so I made every decision
below myself.

## Summary of the claim

In every valid game of the sealed Setup (the model of [PZ03], Section 5, any `n ≥ 1`, no
interiority assumption), at the constant feedback Nash equilibrium:

1.  in every subgame, player `i`'s Shapley value is its own cost under any optimal cooperative
    profile plus a constant `τ_i = γa²/ρ · (D_n(x_i) - mean D_n)`, and the `τ_i` sum to `0`;
2.  the IDP is player `i`'s instantaneous cooperative cost plus `ρ τ_i`;
3.  a player with a larger `ē` never pays more, and strictly less under a stated condition;
4.  `τ = 0` exactly when every `ē_i ≤ a`, or every `ē_i ≥ n a`, or all `ē_i` are equal;
5.  for `n ≤ 4` the IDP is nonnegative, and for every `n ≥ 5` some game has a negative IDP at
    `t = 0`.

## Earlier required changes (round 1)

All three are done. I checked each against its "Done when" condition.

1.  **`n ≥ 2` for the shape of `D_n`.** Done.
    *   `claim.md`: the paragraph that defines `D_n` restricts every property of its shape to
        `n ≥ 2`, gives `D_1`, and says that `τ = 0` for `n = 1`. Part 3's parenthetical,
        including `-n(8n-7)/12`, begins "For `n ≥ 2`".
    *   `summary.md` and the `claim` field of `result.json` say "for `n ≥ 2`" and "for `n = 1`,
        `τ = 0`".
    *   The docstring of `Claims/ShapleySidePayments.lean` says the same.
    *   `git diff 51313ab 6e00bcc -- lean/` shows that the docstring is the only Lean change.
        The definitions and `Stmt_shapleySidePayments` are unchanged.
2.  **The priority claim in `summary.md`.** Done. "First statements about the Shapley allocation"
    is gone. `summary.md` now names `minimax_shapley_shift` and claims only the closed form of the
    Shapley value and its side payments, and the sign of its IDP, when a bound binds.
3.  **A record for Wu, Tur and Ye, arXiv:2504.12059.** Done, and `python -m loopgt status`
    accepts `sources.json`. I checked the record against the arXiv abstract page (below).

The response also takes up four of the five suggestions:

*   it cites `isConstantFNE_iff`;
*   it gives the `n = 6` example in which every player emits, labelled L5;
*   it discusses [BT14];
*   it explains what a negative IDP means.

The text of each is correct. The `n = 6` value is confirmed below.

## Soundness

### Verification

*   `python -m loopgt audit pollution_shapley` (run in this review, exit 0):
    `LoopGT.PollutionShapley.ShapleySidePayments.shapleySidePayments` is `proved`.
    *   Axioms: `propext`, `Classical.choice`, `Quot.sound`. No literature axioms.
    *   The other targets of the domain are `proved` too.
*   The proof folder `Claims/ShapleySidePayments/` (`Index.lean`, `Formula.lean`,
    `Proof.lean`) holds no `sorry`, `admit`, `axiom` or `native_decide`.
*   `python -m loopgt freeze check`: frozen files OK.
*   The claim has no certificates and the domain has no checker, so there was nothing for
    `verify`. The trust level is L1, as stated. The one L5 example, `n = 6`, is labelled as L5
    where it is stated.

### Faithfulness

The statement is about the sealed Setup's own objects. I read their definitions in
`Setup.lean`, lines 87-264:

*   `Valid`, `IsConstantFNE` and `IsCooperativeOptimal`, optimality over all admissible
    profiles;
*   `playerCost`, the cost of `{i}` alone under a profile;
*   `charFun`, singletons at their Nash cost and other coalitions at their optimum against `eN`;
*   `shapley`, with the weights `(n-k)!(k-1)!/n!`;
*   `coopStock`;
*   `idp`, which is [PZ03]'s (4) with the derivative taken within `[0, ∞)`.

"Own cooperative cost" (`playerCost` at an optimal grand-coalition profile) and "IDP" therefore
mean what `claim.md` says.

Rule 2 is met:

*   `Holds family True (...)` stands beside `Witness family True`, and
    `Holds family (n ≤ 4) (...)` beside `Witness family (n ≤ 4)`;
*   `Witness family (∃ i, τ_i ≠ 0)` shows that the side-payment part has content;
*   part 5's existence is a `Witness` for each `n ≥ 5`.

No Core predicate expresses the equalities of parts 1 and 2, so `Holds` is the right form.
Parts 1 and 2 quantify over every constant FNE and every optimal profile. The restriction to
equilibria constant in the stock is the Setup's (`IsConstantFNE`), and the first paragraph of
`claim.md` names it. Uniqueness of the equilibrium, which the text states, is the domain lemma
`isConstantFNE_iff` (`Lemmas/Value.lean`, line 97), and the text now cites it.

### The Explorer's refutation attempt, checked

The Explorer (`review_refutation.md`, run `20261205T032719Z-explorer-claude-code-6d3b`) reports
no counterexample. I rechecked every instance it gives with my own script,
`runs/20261205T033114Z-reviewer-claude-code-2c54/scratch/check.py`.

How the script works:

*   It uses exact rational arithmetic, straight from the Setup.
*   Coalitions of size at least 2 have members at the pointwise optimum `max(0, ē_l - |K|a)`
    and outsiders at `max(0, ē_l - a)`. Singletons are at their Nash cost.
*   The discounted cost of a constant profile is in closed form.
*   The Shapley value is computed by brute force over all `2^n` coalitions.
*   `β_i = ρ φ_i - (∂φ_i/∂S) Ṡ^I`. The script checks that the slope in `S` is `π/(ρ+δ)` for
    every player.
*   The claim's formula is used only for comparison.

Results:

*   `n = 1`, `ρ = δ = γ = 1`, `π = 2`, `ē = (0)`: `τ = 0`, `β_0(0) = 0`. Confirmed.
*   `n = 2`, same parameters, `ē = (0, 2)`: `φ(S=0) = (3/4, 5/4)`, `φ - W = (3/4, -3/4) = τ`.
    Confirmed. This is the claim's witness for `τ ≠ 0`.
*   `n = 5`, `x = (7/3, 0, 0, 0, 0)`, `S^0 = 0`: `β_0(0) = -2/15`, the same value by brute
    force and by part 2's formula. Confirmed. With `x_0 = 2` I get `-1/10`, also as reported.
*   `x = ((n-1)/2, 0, ...)`: `β_0(0) = -5/6, -13/7, -203/64, -43/9, -267/40` for `n = 6..10`
    (and `-195/22` for `n = 11`). Confirmed.
*   `n = 6`, `a = γ = 1`, `x = (3, 7/6, ..., 7/6)`: `β_0(0) = -215/432`, with Nash emissions
    `(2, 1/6, ..., 1/6)`, so every player emits. Confirmed.
*   `D_n` on `[n, ∞)` equals `-n(8n-7)/12` for `n = 2..8`. Confirmed.
*   `h(x) = min(x,n)²/2 + (1 - 1/n) D_n(x)`, on a `1/120` grid of `[0, n+1]`: the minimum is
    `0` for `n = 2, 3, 4`, `-2/15` at `7/3` for `n = 5`, `-11/12` at `3` for `n = 6`,
    `-113/56` for `n = 7` and `-55/16` for `n = 8`. Confirmed.
*   1500 random games (seed 1205): `n = 1..6`, random rational `ρ, δ, γ, π`, `x_i` on a `1/6`
    grid with integer kinks and forced ties, `S` from `-5/2` to `5/2`. I checked:
    *   part 1 and `Σ τ = 0`;
    *   part 2 at `t = 0` and at another stock on the path;
    *   both parts of part 3;
    *   both directions of part 4;
    *   part 5's nonnegativity for `n ≤ 4`.

    There were 0 failures.

One remark in the report is wrong, but it does not concern the claim. The "Note for the
Reviewer" and the `part5.py` bullet say that for `n = 4` the infimum `0` of `h` "is also
attained at `x = 3`, so the claim is tight there".

*   Exactly, `D_4(3) = 11/3 - 4 - 9/2 = -29/6`, so `h(3) = 9/2 - (3/4)(29/6) = 7/8`, not `0`.
*   On `x ≥ 1`, the minimum of `h` for `n = 4` is about `1/3`, near `x = 5/3` on a `1/240`
    grid. So for `n = 4` the infimum `0` is reached only at `x = 0`.
*   The Explorer seems to have confused `h` with the proof sketch's lower bound `(x - 3)²/8`,
    which does vanish at `x = 3`.
*   `claim.md` makes no tightness claim for `n = 4`. The dichotomy it states ("`n ≤ 4`:
    nonnegative; `n ≥ 5`: some negative") is unaffected.

So no counterexample survives, and none of my own checks found one. The Lean proof covers what
numerical checks cannot: real parameters, optimal profiles that differ from the constant one on
null sets, and every `t ≥ 0`.

### Honest labelling

*   The title says "when emission bounds bind". The theorem holds in every valid game, so the
    title claims no more than is proved.
*   The statement, the five parts and the "So ..." paragraph of `claim.md` say no more than the
    Lean statement, and the restriction to constant FNE is named.
*   The direction of payments is right: positive `τ` means the player pays, and part 3 gives
    `τ_j ≤ τ_i` when `ē_i ≤ ē_j`. So players with smaller `ē` pay, and players with larger `ē`,
    who abate `min(ē, na)` and so abate more, receive.
*   The text explains that a negative `β` is a net payment and not a failure of time
    consistency. That is correct for the Setup's `idp`.
*   The one L5 example is labelled L5.
*   The interior case of part 4 is called "a short corollary of [PZ03]". It is: [PZ03] (15)
    equals `γ/2 (3a)² + π S^I(t)`, each player's own instantaneous cooperative cost.
*   `summary.md` gives the review level `draft` and the Setup level `agent`. It does not present
    the result as final.

### Source records

*   **[PZ03].** I read the copy in `notes/sources/pz2003.pdf` by text extraction: title page
    (PII `S0165-1889(01)00053-7`), the introduction on page 383, Section 5 and Section 5.6 with
    (15). I also searched the whole text for interior or corner solutions, binding bounds,
    transfers relative to own cost, and the sign of the IDP: none are discussed.
    *   The authors, full names, title, venue, pages, year and DOI are right.
    *   `model`, Section 5, and `contains_result`, Section 5.6 (15), say what the text says
        there. The interior case of part 4 is read off (15).
    *   The quotation "how to design transfer mechanisms" is on page 383, as cited.
*   **[LPHBA18].** I read https://hrcak.srce.hr/file/316734 by text extraction.
    *   The title page prints "Muhammad Luqman, Sui Peng, Shaoan Huang, Amina Bibi & Najid
        Ahmad", 31:1, 1717-1736, DOI `10.1080/1331677X.2018.1515642`, as the record says.
    *   Section 2 restates [PZ03]'s model with `0 ≤ z_i ≤ z̄_i`.
    *   (35) is `p y^I(t) + n²p²/(2c(ρ+δ)²)`, the interior formula, as the note says.
*   **Wu, Tur, Ye.** I read the arXiv abstract page through a fetch agent: title, the full names
    Yilun Wu, Anna Tur and Peichen Ye, v1 of 16 April 2025, math.OC, no journal reference, and
    an abstract describing two farsighted players, one myopic player, seasonal regime shifts and
    a seasonal IDP. The record is right.
*   **[BT14].** I read the working paper (the record's second link, CIREQ Cahier 03-2013) by
    text extraction. It assumes interior solutions, in its (11): "We shall focus on interior
    solutions". Its subject is the sensitivity to `π_i`. The DOI and the EconPapers record match
    the journal version. The record and its note are right. The journal text is unread (below).
*   Every source that `claim.md`, `summary.md` and `evidence.md` cite has a record.
*   The claim states no `improved_to` and no `answered` use, and it claims to improve no bound,
    so nothing is missing there.

## Significance

*   **Novelty (criterion 4).** My search (`review_literature.md`) found no source that computes
    any of the following for [PZ03]'s model when an emission bound binds:
    *   the Shapley value;
    *   its gap to each player's own cooperative cost;
    *   the direction of that gap;
    *   the sign of the IDP.

    What I read:
    *   [PZ03] itself treats only the interior closed forms.
    *   [LPHBA18] restates the interior formula.
    *   The [BT14] working paper assumes interior emissions.
    *   Gromova and Plekhanova (2015) and Gromova, Marova and Gromov (arXiv:1907.07528) use a
        different model and make no comparison with own cooperative payoffs.

    The strongest baseline is [PZ03]'s (15). It implies, without saying so, that in the
    interior case the IDP is each player's own instantaneous cost. That is part 4's interior
    case, and the claim labels it a corollary. That an IDP can be negative is a generic concern
    in the time-consistency literature (the irrational-behaviour-proof condition of Yeung 2006).
    No source gives it for this model or gives a threshold in `n`. The rest answers, for the
    allocation [PZ03] proposes, the question its introduction poses ("how to design transfer
    mechanisms"). That question has a motivation independent of the proof.
*   **Meaningful (criterion 5).** A bound binds in the grand coalition as soon as some
    `ē_i < n a`. Since `n a` grows with `n`, every heterogeneous game with a small emitter is in
    this region. It is the natural case of a few large and many small emitters, not a corner.
    *   Transfers are nonzero on an open set of parameters.
    *   The negative IDP does not need non-emitting players: in the `n = 6` example, which I
        confirmed, every player emits at the Nash equilibrium.
*   **Standard argument (criterion 6).** Each step of the proof is standard:
    *   the linear-state reduction to pointwise optimisation;
    *   the Shapley value of a game additive over members with size-dependent terms;
    *   the cut game;
    *   an Abel summation.

    The conclusion, however, changes at instances people care about.
    *   [PZ03]'s case needs no transfer and has a nonnegative IDP.
    *   Outside it, transfers are needed exactly outside three named cases, and they run from
        small to large emitters.
    *   From five players on, the IDP can be negative.

    The exact threshold, `n = 5` with the extremum `-2/15` at `x = 7/3`, comes from a piecewise
    optimisation, not from substituting into a printed formula. These are not closed forms that
    the source prints, over a region that the Setup assumes.

**Strongest reason for a lower grade that I considered.** The domain's two sealed siblings,
`minimax_shapley_shift` and `price_of_anarchy`, were graded `INCREMENTAL` for a linear-state
reduction followed by a short computation. A referee could call this claim one more Shapley
computation in an LQ game whose characteristic function separates. The direction of the
transfers, from low to high abaters, is what intuition would guess.

**Why it fails.**

*   The claim is not one formula with an effect confined to a corner. It gives the complete
    Shapley allocation of the model in every valid game, as own cost plus an explicit transfer.
*   It characterises exactly when the allocation is self-financing.
*   It proves an exact threshold in `n` for a qualitative change, the negative IDP, that
    intuition does not predict. I found no way to guess `n = 5` without the computation.
*   It holds on an open, interpretable region of parameters.

Confidence in the grade: medium.

*   I could not read the journal version of [BT14], only its working paper.
*   I could not read Petrosyan and Zaccour's Handbook chapter (2018).
*   The Russian-school proceedings were partly unreadable to my fetches.
*   A general remark that the Shapley IDP of [PZ03] can need transfers may exist in that
    literature. It would not contain the closed form, the characterisation or the threshold.

## Required changes

none

## Source checks

| Source | Text read | Record |
|---|---|---|
| [PZ03] L. Petrosjan, G. Zaccour, "Time-consistent Shapley value allocation of pollution cost reduction", JEDC 27(3) (2003) 381-398, DOI 10.1016/S0165-1889(01)00053-7 | yes: `notes/sources/pz2003.pdf`, text extracted; title page, introduction, Sections 3 and 5, 5.6 with (15), and a search of the whole text | right |
| [LPHBA18] M. Luqman, S. Peng, S. Huang, A. Bibi, N. Ahmad, "Cost allocation for the problem of pollution reduction: a dynamic cooperative game approach", Economic Research-Ekonomska Istraživanja 31(1) (2018) 1717-1736, DOI 10.1080/1331677X.2018.1515642 | yes: https://hrcak.srce.hr/file/316734, text extracted; title page, Section 2, Section 4.1 with (34)-(36) | right |
| Y. Wu, A. Tur, P. Ye, "Sustainable cooperation on the hybrid pollution-control game with heterogeneous players", arXiv:2504.12059 (2025) | abstract page only, through a fetch agent | right: title, full names, version, class, no journal reference; `read: abstract` and empty `uses` |
| [BT14] H. Benchekroun, F. Taherkhani, "Adaptation and the Allocation of Pollution Reduction Costs", Dynamic Games and Applications 4(1) (2014) 32-57, DOI 10.1007/s13235-013-0085-8 | working paper (second link) read by text extraction; journal text not read | right; the note describes the working paper correctly |

## Suggestions

*   Put the `n = 6` example, with every player emitting at the Nash equilibrium, into Lean as a
    second witness of part 5. It would raise that sentence from L5 to L1 and answer the "corner"
    objection inside the theorem.
*   Drop the unused hypotheses `0 ≤ x` in `Index.lean` and `Formula.lean` when the proof is next
    touched. This is cosmetic.
*   A further result would sharpen the picture: the exact minimum of `β_i(0)/(γa²)` as a function
    of `n` (`-2/15, -11/12, -113/56, -55/16` for `n = 5..8`), or its order of growth.
*   For the operator, not the Researcher: `python -m loopgt status` reports
    `results/shapley_side_payments/runs.json: no entry for
    20261205T032231Z-researcher-claude-code-7860, which result.json names`. Agents do not write
    `runs.json`, so the pipeline should record that research run when it commits this round.

## Unverified sources

*   H. Benchekroun and F. Taherkhani, "Adaptation and the Allocation of Pollution Reduction
    Costs", Dynamic Games and Applications 4(1) (2014) 32-57, DOI 10.1007/s13235-013-0085-8.
    *   The journal text is paywalled. I read its EconPapers abstract and the working paper,
        CIREQ Cahier 03-2013, by text extraction. The working paper assumes interior emissions
        (its (11)) and computes no side payment relative to own cost.
    *   If the journal version, unlike the working paper, treated binding bounds or compared the
        Shapley value with own cooperative cost, it could lower the grade. I think this unlikely
        (confidence high): the abstracts agree.
*   L. A. Petrosyan and G. Zaccour, "Cooperative Differential Games with Transferable Payoffs",
    in Handbook of Dynamic Game Theory (2018), DOI 10.1007/978-3-319-44374-4_12.
    *   I could not read it. Search snippets show that it surveys time consistency, IDPs and the
        Shapley value, and it may restate [PZ03]'s example.
    *   It might remark that in [PZ03]'s interior case the Shapley IDP equals own cooperative
        cost (part 4's interior case, already labelled a corollary), or that IDPs can be
        negative in general. That would not touch the closed form, the characterisation or the
        threshold `n = 5`. Treating binding emission bounds there is unlikely (confidence
        medium-high).

## Source records

```json
[
  {"authors": ["L. A. Petrosyan", "G. Zaccour"],
   "title": "Cooperative Differential Games with Transferable Payoffs",
   "venue": "Handbook of Dynamic Game Theory, Springer, pages 595-632",
   "year": 2018, "doi": "10.1007/978-3-319-44374-4_12", "arxiv": null,
   "links": ["https://link.springer.com/10.1007/978-3-319-44374-4_12",
             "https://econpapers.repec.org/RePEc:spr:sprchp:978-3-319-44374-4_12"],
   "read": "none",
   "note": "Survey chapter by the authors of [PZ03] on time consistency, IDPs and the Shapley value in cooperative differential games; not read. It may restate the pollution example of [PZ03] and may remark on transfers or on the sign of IDPs; unlikely to treat binding emission bounds.",
   "uses": []}
]
```

**Strongest reason to reject that I considered.** A counterexample to some part, most of all to
part 5's threshold or to part 4's "only if". The Explorer's attempt and my own exact
brute-force checks found none. The one wrong remark in the refutation report, tightness at
`x = 3` for `n = 4`, concerns a lower bound, not the claim. The Lean audit proves the statement.
All round-1 wording defects are fixed, and the source records are right.

SIGNIFICANCE: SUBSTANTIVE
VERDICT: APPROVE
