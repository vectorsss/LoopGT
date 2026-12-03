# Review: `price_of_anarchy`

Reviewer run `20261203T233343Z-reviewer-claude-code-b589`, round 1. Unit reviewed:
`domains/pollution_shapley/claims/price_of_anarchy.json` and
`lean/LoopGT/Domains/PollutionShapley/Claims/PriceOfAnarchy.lean`, with the proof
`Claims/PriceOfAnarchy/Proof.lean`. My literature search, written before I read the
Researcher's files, is `review_literature.md`.

## Summary of the claim

In the model of Petrosjan and Zaccour (2003), Section 5 (sealed Setup `pollution_shapley`), with
`n` players: at the constant feedback Nash equilibrium, the total cost of the players is at most
`r_n = n²/(2n-1)` times the grand coalition's minimal cost, in every subgame with `S, t ≥ 0`. The
bound is attained for every `n`, so the ratio is unbounded over the family. Under
`InteriorEmissions` the sharp bound is `q_n = (2n²-2n+1)/n² < 2`, also attained, and
`q_n < r_n` for `n ≥ 2`.

## Soundness

**Verification.** I ran `python -m loopgt audit pollution_shapley` myself. Entry
`LoopGT.PollutionShapley.PriceOfAnarchy.priceOfAnarchy`: `proved`, with the axioms `propext`,
`Classical.choice` and `Quot.sound`, no literature axioms, and no `vacuous` warning. The unit is
reported as `draft`, as expected before a seal. The claim cites no certificates, so there was
nothing for `verify` to check. `freeze check`: frozen files OK. Trust level L1.

**Faithfulness.** The statement is about the sealed Setup's `Game`, `family`, `IsConstantFNE`,
`nashCost` and `coalitionValue Finset.univ`. The claim-local definitions (`anarchyBound`,
`interiorAnarchyBound`, `nashTotalCost`, `AnarchyAbove`, `AttainsAnarchy`) say what their
docstrings say. Each `Holds` stands beside a `Witness` of the same condition (parts 1 and 3). The
lower side uses `Witness` with `AttainsAnarchy` (which requires `F(I, S^0, 0) > 0`, as [BZ11],
Definition 2 requires `J° > 0`) and `Exceeds`. The reason given for `Holds` rather than
`NeverExceeds` (a bound depending on `n`) is sound, and `Holds` here is the stronger statement:
it covers every subgame, not only the initial state.
*   `coalitionValue Finset.univ` does not depend on `eN`, since `FixesOutside univ` fixes no
    player.
*   I read the proof. It reduces both totals to per-player flow terms plus a common stock term,
    through the domain lemmas `isConstantFNE_iff`, `coalitionValue_eq` and `coalitionCost_const`.
    It then proves `(2n-1) N_i ≤ n² D_i` in three cases by sums of squares, and
    `n² N_i ≤ (2n²-2n+1) D_i` in the interior case. The witnesses are explicit: `ρ = δ = γ = 1`,
    `π = 2`, `S^0 = 0`, with `ē_i = 2 - 1/n` or `ē_i = n`.
*   My own derivation (`review_literature.md`, last section) agrees. I also checked exactly, in
    rational arithmetic, the case identities for `n ≤ 8` and the bounds on 20000 random
    heterogeneous games with a stock term. The script is `check.py` in my run directory.

**Honest labelling.** Two defects, both wording; see the required changes.
1.  The restriction to equilibria that are constant in the stock is missing from the title, and
    `claim.md` calls the equilibrium unique without that qualification. The Setup adds this
    restriction to the source; the domain itself asks, as an open challenge, whether other
    stationary feedback equilibria exist (`stock_dependent_feedback_equilibria`).
2.  The sketch states a false identity.

Apart from these, `claim.md`, `summary.md` and `result.json` name the constant feedback
equilibrium wherever they state the bound, and they name the interior condition where it is used.
The summary gives review level `draft` and Setup level `agent`, and presents nothing as final.

**The Explorer's refutation report** (`review_refutation.md`). It gives no counterexample
(`REFUTATION: none`). I checked every instance it gives by hand:
*   `n = 2`, `ρ = δ = γ = 1`, `π = 2`, `ē = (3/2, 3/2)`, `S^0 = 0`: Nash emissions `1/2`, `N = 3`;
    cooperative emissions `0`, `D = 9/4`; ratio `4/3 = r_2`. Right.
*   The same game with `ē = (2, 2)`: `N = 5`, `D = 4`, ratio `5/4 = q_2`. Right.
*   `n = 1`, `ē = 1`: `N = D = 1/2`, ratio `1`. Right.
*   Its derivation of the per-player terms and of `N - D = (n-1)²/2` on `x ≥ n` is right.

The report misses one point. It finds the ratio to be `1` on `x ∈ [0, 1]`, yet says that nothing
in its derivation disagrees with the identities the sketch quotes. The sketch says
`r_n D - N = 0` there, which contradicts a ratio of `1` for `n ≥ 2` (required change 2). That
does not touch the theorem. The report's floating-point checks of constant-profile optimality
(L5) are superseded by the Lean proof. I found nothing that refutes any part of the claim.

**Source records.** Both records are right; see the table. What the result does with its sources:
*   No record carries `improved_to` or `answered`.
*   The claim does not say that it improves a bound printed in a source; it computes a quantity
    that no source it cites gives. So no such field is missing.
*   The `title` of `result.json` is the subject of required change 1.

## Significance

**Novelty.** Strongest baseline, by my own search:
*   For the interior case: the closed forms (6), (7), (10) and (11) of [PZ03], which I read
    (Section 5, local copy). From them `q_n` is a two-line computation over the region where they
    hold. That is the rubric's own example of a corollary (criterion 6).
*   For the whole family, with binding emission bounds: no source I found states `n²/(2n-1)`, or
    that the ratio is unbounded for this model.
*   The closest work I found is Parilina, Sedakov and Zaccour (EJOR 2017): an analytic price of
    anarchy, with lower and upper bounds, in a linear-state dynamic pollution game, coauthored by
    an author of [PZ03]. Neither `claim.md` nor `evidence.md` mentions it. I could read only its
    abstract (see **Unverified sources**). It is set on an event tree, in discrete time, and its
    abstract speaks of bounds in the parameters of an analytic PoA; I think it unlikely that it
    treats binding emission bounds.

So the binding-case half is new, as far as anyone has read.

**Meaningful.** Yes. The worst games have moderate maximal emissions, `a ≤ ē_i < n a`, a region
that grows with `n`. The conclusion changes qualitatively at instances a modeller of this game
would use: the source's interior picture gives a loss below a factor `2`, and the whole model
gives a loss of about `n/2`.

**Standard argument.** This is where the claim is weak.
*   Because the state enters linearly, every player has a dominant constant strategy
    `max(0, ē_i - a)`, and the coalition's optimum is the pointwise clamp `max(0, ē_i - n a)`. The
    game is then a static, separable game.
*   The price of anarchy of a separable game is the largest ratio of the per-player terms, and
    here that is a one-variable maximisation of a ratio of piecewise quadratics.
*   The tight value and its witness follow in a few lines (`review_literature.md`).
*   The model is the source's own simplified illustration ("a simplified version of the model in
    Germain et al. (1998)", [PZ03], Section 5), not a model that people use for calibrated
    policy work.

A referee would see a correct, clean and new remark, and a short one.

**Grade: INCREMENTAL.** It fails criterion 6 for its interior half: a corollary of the closed
forms (6) and (10) of [PZ03] over the region where the source computes them. For its binding half
the gain is small: the standard reduction (linear state, so dominant constant strategies, so a
separable static game) followed by a one-variable maximisation. The strongest reason for a higher
grade that I considered: the unbounded `n/2` growth, against `< 2` in the interior, is a
qualitative conclusion that no source states and that matters to anyone who reads [PZ03]'s
numbers as typical. It does not lift the grade, because the novelty lies in the short computation
of one more case of a known reduction, not in a new argument. It also stands on a Setup that
fixes the equilibrium class; with stock-dependent feedback equilibria (open in this domain) the
worst case over all feedback equilibria is unknown.

## Required changes

1.  [wording] Name the restriction to equilibria that are constant in the stock in the title, and
    drop the unqualified uniqueness of the equilibrium.
    *   The title of `result.json`, of `claim.md` and of `summary.md` reads "The price of anarchy
        of the Petrosjan-Zaccour pollution game is n²/(2n-1)". The theorem bounds the ratio only
        at constant feedback Nash equilibria (`IsConstantFNE`). The Setup adds that class to
        [PZ03], whose Step 2 takes a stationary feedback equilibrium and whose Section 4.2 allows
        several.
    *   Whether stock-dependent stationary feedback equilibria exist is an open challenge of this
        domain (`stock_dependent_feedback_equilibria`). [BZ11], Definition 2, which `claim.md`
        invokes, takes the worst case over all equilibria. So the unqualified title and the
        phrase "(the definition of [BZ11], Definition 2, with the equilibrium unique)" in
        `claim.md` claim more than the theorem proves.
    *   For example: "Price of anarchy n²/(2n-1) of the Petrosjan-Zaccour pollution game at
        constant equilibria" (at most 90 characters).

    Done when:
    *   the `title` of `result.json` and the headings of `claim.md` and `summary.md` say that the
        bound is at the constant (in the stock) feedback Nash equilibrium;
    *   `claim.md` says that the equilibrium is unique among the strategies constant in the
        stock, and that stock-dependent feedback equilibria, if any exist, are not covered.

2.  [wording] Correct the false identity in the sketch of `claim.md`.
    *   "Why it holds (sketch)" says that `r_n D - N` is `0` for `x ≤ 1`. There
        `N(x) = D(x) = x²/2`, so `r_n D - N = (r_n - 1) x²/2`, which is positive for `n ≥ 2` and
        `x > 0`.
    *   The proof treats this case correctly (`flow_le_aux`, first case); only the text is wrong.

    Done when: the sketch gives `r_n D - N = (r_n - 1) x²/2 ≥ 0` (or an equivalent correct
    expression) for `x ≤ 1`.

## Source checks

| Source | Read by me | Check |
|---|---|---|
| L. Petrosjan, G. Zaccour, *Time-consistent Shapley value allocation of pollution cost reduction*, JEDC 27(3) (2003) 381-398, doi:10.1016/S0165-1889(01)00053-7 | yes: Section 5 and the conclusion, local copy `notes/sources/pz2003.pdf`; metadata against Crossref | right. Authors, full names, title, venue, volume, issue, pages, year and DOI agree with Crossref. Role `model`, place Section 5: right. The note's account is right: closed forms (6), (7), (10), (11), and no ratio is computed (the conclusion speaks only of "the actual savings resulting from cooperation"). |
| T. Başar, Q. Zhu, *Prices of Anarchy, Information, and Cooperation in Differential Games*, Dyn. Games Appl. 1(1) (2011) 50-73, doi:10.1007/s13235-010-0002-3, arXiv:1103.2579 | partly: the arXiv abstract and Definition 2 (arXiv PDF); metadata against Crossref and the arXiv page | right. Authors, full names, title, venue, pages, DOI and arXiv id agree. Crossref dates the article 2010-09-14 (online first) and the volume 1(1) is 2011, which the note explains. Definition 2 is the worst-case ratio of the total game cost to the optimal social cost, with `J° > 0`, as `claim.md` says. Empty `uses` with an explanatory note: right, since it is a different model. |

Every source that `claim.md`, `evidence.md` and `summary.md` cite has a record.

## Suggestions

*   Cite and discuss Parilina, Sedakov and Zaccour (2017) in the baseline of `claim.md` and in
    `summary.md`. It is the closest work found: a price of anarchy derived analytically, with
    bounds, in a linear-state pollution game, coauthored by an author of [PZ03]. At least say
    what is known of it from the abstract, and that it is set on an event tree. The review adds
    its record to `sources.json` (below, **Source records**); keep that record rather than adding
    a second one with the same DOI.
*   `claim.md` says "the worst case has `S = 0` and every `x_i = 2 - 1/n`". The maximisers are
    `S = 0` and every `x_i ∈ {0, 2 - 1/n}` with at least one positive: players with `ē_i = 0`
    contribute nothing to either total. "Is attained at" would be accurate.
*   A use `{"role": "contains_result", "place": "Section 5, (6) and (10)", "value": null}` on the
    record of [PZ03] would record that the interior half follows from its closed forms, as
    `claim.md` already says.
*   A stronger claim: the worst case of the ratio over all stationary feedback equilibria. It
    depends on the open challenge `stock_dependent_feedback_equilibria`. Linear-state games
    usually also have nonlinear Markov equilibria, which may be worse, and a reduction from the
    one to the other would be a substantive result.

## Unverified sources

*   E. Parilina, A. Sedakov, G. Zaccour, *Price of anarchy in a linear-state stochastic dynamic
    game*, European Journal of Operational Research 258(2) (2017) 790-800,
    https://doi.org/10.1016/j.ejor.2016.09.025.
    *   Read: the abstract only, on IDEAS and EconPapers, and the GERAD page of its working paper,
        Cahier G-2016-15, *Price of anarchy in a dynamic game of environmental management*
        (2016), https://www.gerad.ca/en/papers/G-2016-15. The GERAD page links no PDF, and the
        publisher's text is paywalled.
    *   It might contain a closed form of the price of anarchy of a linear-state emission game
        with quadratic emission cost and linear damage, as a function of `n`. The interior value
        `q_n` could then be a special case of it, which would leave the grade INCREMENTAL. It
        might also treat binding emission bounds and give `n²/(2n-1)` or the unboundedness. That
        would lower the grade to KNOWN.
    *   My confidence that it does not contain the binding-case worst case: moderate. Its abstract
        speaks of bounds in the parameters of an analytically derived PoA, in an event-tree
        model, which suggests an interior analysis. It does not affect the verdict.

## Source records

```json
[
  {"authors": ["E. Parilina", "A. Sedakov", "G. Zaccour"],
   "title": "Price of anarchy in a linear-state stochastic dynamic game",
   "venue": "European Journal of Operational Research 258(2), pages 790-800",
   "year": 2017, "doi": "10.1016/j.ejor.2016.09.025", "arxiv": null,
   "links": ["https://doi.org/10.1016/j.ejor.2016.09.025", "https://ideas.repec.org/a/eee/ejores/v258y2017i2p790-800.html"],
   "read": "abstract",
   "note": "Added by the Reviewer. Abstract read on IDEAS and EconPapers; working paper GERAD Cahier G-2016-15 (2016), https://www.gerad.ca/en/papers/G-2016-15, without a PDF. Analytic price of anarchy, with lower and upper bounds, in a linear-state pollution game on an event tree; may contain the interior ratio of this claim as a special case.",
   "uses": []}
]
```

## Decision

The claim is verified at L1, faithful to the sealed Setup, and true. I confirmed every instance of
the refutation report, and it holds no counterexample. Two wording defects stop approval:
*   the title, and the uniqueness claim in `claim.md`, do not name the Setup's restriction to
    equilibria constant in the stock, which matters because other stationary feedback equilibria
    are an open question in this domain;
*   the sketch states a false identity.

Both can be fixed without touching the claim unit. The grade is INCREMENTAL:
*   the interior half is a corollary of the closed forms (6) and (10) of [PZ03];
*   the binding half is new but follows from the standard reduction (dominant constant strategies
    in a linear-state game, a separable static game) by a one-variable maximisation.

SIGNIFICANCE: INCREMENTAL
VERDICT: REVISE
