# Recheck of `shapley_side_payments` against two texts its review could not read

Run `20261206T195306Z-reviewer-claude-code-1566`. I extracted both PDFs with `pdftotext -layout`
into the run directory and read them from beginning to end, appendices and reference lists
included. The places I searched for statements about these two sources are `claim.md`,
`summary.md`, `result.json`, `sources.json`, `evidence.md`, `response.md`, `review.md`,
`review_literature.md`, `review_refutation.md`, and the claim unit in
`domains/pollution_shapley/claims/`. Only the first group, plus `review.md` and
`review_literature.md`, says anything about these sources. Nothing else in the unit was judged.

## H. Benchekroun and F. Taherkhani, "Adaptation and the Allocation of Pollution Reduction Costs" (`notes/sources/pollution_shapley/benchekroun-taherkhani-2014.pdf`)

The copy is the Springer journal article: header "Dyn Games Appl", DOI
10.1007/s13235-013-0085-8, "© Springer Science+Business Media New York 2013". This copy prints
no volume, issue or page numbers.

**What the unit says about it.**

1.  `claim.md`, Baseline, [BT14]:
    *   the paper allocates the cost of pollution reduction by a time-consistent Shapley value
        and studies how that allocation changes when countries adapt, that is, when their damages
        change;
    *   the Reviewer of round 1 calls it the closest follow-up that uses [PZ03]'s Shapley value
        and its IDP;
    *   the abstract mentions no binding bound, no side payment and no IDP;
    *   the round-1 Reviewer reports that the working paper assumes interior emissions, computes
        no side payment and does not discuss the sign of the IDP;
    *   it is unknown whether the journal version goes further. If it treated binding bounds or
        compared the Shapley value with each player's own cooperative cost, parts 1 to 4 could be
        partly known.
2.  `claim.md`, Sources: H. Benchekroun and F. Taherkhani, *Adaptation and the Allocation of
    Pollution Reduction Costs*, Dynamic Games and Applications 4(1) (2014) 32-57, DOI
    10.1007/s13235-013-0085-8.
3.  `sources.json` record. It has the same authors, title, venue and DOI as the Sources entry
    above, `read: abstract` and empty `uses`. Its note says:
    *   the paper uses [PZ03]'s model with damages `π_i S`;
    *   it assumes interior emissions (its (11));
    *   it studies how the Shapley value and its IDP respond to `π_i`;
    *   it has no binding bound, no comparison with own cooperative cost and no sign of the IDP;
    *   the journal version might differ.
4.  `review_literature.md`:
    *   [PZ03]'s model with player-specific `π_i`;
    *   "We shall focus on interior solutions and therefore assume that" (its (11));
    *   comparative statics of the Shapley value in the damages;
    *   it remarks that a derivative of the IDP "can take negative values", not the IDP itself;
    *   transfers appear only in its literature review;
    *   binding bounds are not treated.
5.  `review.md` and `summary.md`/`result.json`:
    *   the working paper assumes interior emissions and computes no side payment relative to
        own cost;
    *   the review rates it unlikely, with high confidence, that the journal version treats
        binding bounds or that comparison;
    *   the source is listed among the unverified sources.

**What the text says.**

*   Abstract and Sections 1 to 2 match the unit's description:
    *   a time-consistent Shapley value allocation of abatement cost;
    *   the sensitivity of that allocation to adaptation, "captured by a change in its damage
        function";
    *   costs `γ/2 (e_i - ē_i)²` on `0 ≤ e_i ≤ ē_i` ((2));
    *   damages `D_i(S) = π_i S` ((3));
    *   the γ-characteristic function, which the paper calls equivalent to [PZ03]'s in this
        linear-state game.
*   The abstract does not name the IDP, a binding bound or a side payment. It does say
    "time-consistent Shapley value allocation".
*   Interior emissions are assumed. After the interior cooperative and noncooperative solutions,
    the text says "We shall focus on interior solutions and therefore assume that
    `π/(γ(ρ+δ)) ≤ ē_i` for all i" ((11)).
    *   This is the journal's own (11), with the wording the review quoted from the working
        paper.
    *   Every value function ((7), (9), (10)), the Shapley value ((13), (14)) and the IDP ((15))
        is derived under it.
    *   Appendix A starts from "The first-order conditions give, for an interior solution".
*   The quadratic-damage Section 6 (three players, `η_2 = η_3 = 0`) also uses interior
    first-order conditions. It treats no bound that binds at `e_i = 0`.
*   IDP:
    *   the paper restates [PZ03]'s `β_j(t) = ρ φ_j - d/dt φ_j` ((15));
    *   Section 4 studies only its derivatives in the damage parameters: Propositions 7a and 7b
        and, for quadratic damages, Proposition 10;
    *   the remark is "Also surprising is the fact that `∂/∂π_m β_m(t)` can take negative
        values";
    *   the paper calls the expression of `β_i(t)` itself "cumbersome" and does not state it;
    *   it never discusses the sign of `β_i` itself.
*   Transfers and side payments:
    *   they appear only in the introduction's literature review (Germain et al.; Botteon and
        Carraro);
    *   no transfer is computed;
    *   the Shapley value is never compared with a player's own cost under the cooperative
        emissions.
*   Remark 2 says the game is convex and the Shapley value lies in the core. This rests on
    Zaccour (2003) and [PZ03]'s Proposition 2, under (11). It does not touch the unit's
    statement that the core question for binding bounds is open.
*   A small point: the paper says that in its linear-state game "each country or coalition of
    countries plays a dominant strategy". This is a remark under (11), not a proof that only
    constant feedback equilibria exist. It does not contradict the unit's hedged mention of the
    open challenge `stock_dependent_feedback_equilibria`.

**Contradictions.** None.
*   What the round-1 Reviewer reported from the working paper holds for the journal text.
*   The open possibility that the unit names, that the journal version treats binding bounds or
    compares the Shapley value with own cooperative cost, does not occur.
*   The sentence "the closest follow-up that uses the Shapley value of [PZ03] and its IDP in
    closed form" is the round-1 Reviewer's description, attributed to that Reviewer. The paper
    states the Shapley value in closed form ((13), (14)). It gives the IDP by [PZ03]'s formula
    (15) and states its derivatives explicitly, but calls `β_i(t)` itself "cumbersome" and does
    not write it out. This is loose wording about which object is in closed form. It is not a
    statement that the text contradicts.
*   The bibliographic data agree with the text: authors, title, journal and DOI.
    *   Volume 4(1), pages 32-57 and year 2014 are not printed on this copy, which is the
        version dated 2013 by its copyright line.
    *   Nothing in the text contradicts them.

## L. A. Petrosyan and G. Zaccour, "Cooperative Differential Games with Transferable Payoffs" (`notes/sources/pollution_shapley/petrosyan-zaccour-2018.pdf`)

The copy is Chapter 13 of T. Başar and G. Zaccour (eds.), *Handbook of Dynamic Game Theory*,
"© Springer International Publishing AG, part of Springer Nature 2018". It has DOI
https://doi.org/10.1007/978-3-319-44374-4_12 and runs from page 595 to page 632. The authors are
Leon A. Petrosyan and Georges Zaccour.

**What the unit says about it.**

1.  `sources.json` record (also the Source records block of `review.md`):
    *   authors L. A. Petrosyan, G. Zaccour;
    *   venue "Handbook of Dynamic Game Theory, Springer, pages 595-632", year 2018, DOI
        10.1007/978-3-319-44374-4_12, `read: none`, empty `uses`;
    *   note: "Survey chapter by the authors of [PZ03] on time consistency, IDPs and the Shapley
        value in cooperative differential games; not read. It may restate the pollution example
        of [PZ03] and may remark on transfers or on the sign of IDPs; unlikely to treat binding
        emission bounds."
2.  `review_literature.md`:
    *   snippets show that the chapter surveys time consistency, IDPs and the Shapley value;
    *   it "could contain a remark on the interior case of [PZ03] (that the IDP equals own
        cooperative cost)";
    *   it is unlikely to treat binding bounds.
3.  `review.md`, Unverified sources:
    *   it may restate [PZ03]'s example;
    *   it might remark that in the interior case the Shapley IDP equals own cooperative cost,
        or that IDPs can be negative in general;
    *   treating binding emission bounds there is unlikely (confidence medium-high).
4.  `summary.md` and `result.json` list it among the unverified sources.

**What the text says.**

*   The chapter is a survey of time consistency in cooperative differential games with
    transferable payoffs. It covers:
    *   characteristic functions α, β, γ and δ, with the δ-CF "attributed to Petrosjan and
        Zaccour (2003)": left-out players play their Nash equilibrium actions;
    *   the Shapley value and the core (Section 4);
    *   the IDP (Definition 4, (13.13)) and time-consistent design (Section 5.2);
    *   Yeung's irrational-behaviour-proofness condition ((13.16));
    *   strong time consistency (Section 6);
    *   random duration (Section 7).
*   Section 5.3, "An Environmental Management Example", is a pollution example in the spirit of
    [PZ03], but it is not [PZ03]'s example:
    *   three players and benefits `α e_i - e_i²/2` with a common `α`;
    *   damages `φ_i x` that differ across players, and `x(0) = 0`;
    *   welfare maximisation;
    *   no bounds on emissions;
    *   the cooperative emissions `(α(r+δ) - Σφ)/(r+δ)` ((13.18)) and the Nash emissions
        `(α(r+δ) - φ_i)/(r+δ)` are unconstrained closed forms;
    *   the example gives the δ-CF, the Shapley values `Sh_1`, `Sh_2`, `Sh_3`, convexity and
        the core;
    *   its IDP is `α_i(t) = r Sh_i(x*(t)) - d/dt Sh_i(x*(t))`, "independently of the
        functional forms".
*   The chapter does not compare the Shapley value or the IDP with a player's own cooperative
    payoff. Its only related sentence is general:
    *   `K_i` "is player i's payoff before any side payment is made, which does not correspond
        in general to the outcome that this player will indeed pocket";
    *   no transfer is computed.
*   It does not discuss the sign of an IDP for its example. In Section 7.1 (random duration) it
    takes an IDP with `α_i(t) ≥ 0` as given. Section 5.2 remarks that the time-consistent IDP
    always satisfies the irrational-behaviour-proofness condition. It nowhere states that an
    IDP can be negative.
*   It treats no binding emission bound. It mentions no lower bound on emissions, and it says
    nothing on interior versus corner solutions.

**Contradictions.** None.
*   The record's description is right: a survey chapter by the authors of [PZ03] on time
    consistency, IDPs and the Shapley value.
*   Its hedged guesses ("may restate", "may remark", "unlikely to treat") make no positive
    claim that the text refutes. The outcomes:
    *   the example is a variant of [PZ03]'s model, with heterogeneous damages and no emission
        bounds, not a restatement;
    *   there is no remark on the sign of IDPs or on own cooperative cost;
    *   it has no binding bounds, as the record expected.
*   Bibliographic data are right:
    *   authors;
    *   title;
    *   Handbook of Dynamic Game Theory, Springer, 2018;
    *   pages 595-632;
    *   DOI.
*   The chapter's IDP formula matches the unit's `Game.idp` / [PZ03] (4):
    `ρ φ_i - d/dt φ_i`, which sums back to the Shapley value along the cooperative path. So does
    its notion of time consistency, under which the unit calls a negative IDP flow "not a
    failure of time consistency".
*   Its remark that in linear-state games "Nash equilibrium emissions are constant (i.e.,
    independent of the pollution stock)" is about the equilibrium found by linear value
    functions in its unbounded example. It proves no uniqueness among stock-dependent feedback
    strategies, so it does not settle the challenge the unit leaves open.

**Effect on the unit.** Neither text weakens the claim's baseline or its novelty statements:
*   neither treats a binding emission bound;
*   neither computes the side payments of the Shapley value relative to own cooperative cost;
*   neither states the sign of an IDP in this model.

The two entries of `unverified_sources` can be dropped: both texts have now been read in full.

## Read in full

*   "Adaptation and the Allocation of Pollution Reduction Costs": notes/sources/pollution_shapley/benchekroun-taherkhani-2014.pdf
*   "Cooperative Differential Games with Transferable Payoffs": notes/sources/pollution_shapley/petrosyan-zaccour-2018.pdf

RECHECK: CONSISTENT
