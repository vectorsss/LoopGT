# Recheck of `price_of_anarchy` against a full text

This recheck covers one text that the review could not read. It checks every statement the unit
makes about that text, and nothing else.

## E. Parilina, A. Sedakov, G. Zaccour, *Price of anarchy in a linear-state stochastic dynamic game*, EJOR 258(2) (2017) 790-800

**The text read.** `notes/sources/pollution_shapley/parilina-sedakov-2017.pdf`, 31 pages, read in
full (extracted with `pdftotext`, scratch copy `psz17.txt` in this run directory). It is the
publisher's **accepted manuscript**, not the typeset version of record. Its cover page gives the
title "Price of Anarchy in a Linear-State Stochastic Dynamic Game", the authors Elena Parilina,
Artem Sedakov and Georges Zaccour, PII S0377-2217(16)30777-9, DOI 10.1016/j.ejor.2016.09.025,
"To appear in: European Journal of Operational Research". It was received on 16 March 2016 and
accepted on 14 September 2016. The manuscript does not print the volume, issue or pages.

**What the text contains.**
*   **Sections 2 and 2.1: the model.** A general linear-state dynamic game played over an event
    tree (DGPET), in discrete time with a finite horizon `T`. It has `m` players, S-adapted
    strategies and compact convex control sets. Rewards are quadratic in the controls (`C1`
    negative definite, a cross term `C2`) and linear in the state, and the terminal reward is
    linear in the state. The analysis is then restricted to a binary tree with identical players
    and a common discount factor.
*   **Theorems 1 and 2.** Closed forms of the S-adapted Nash equilibrium and the cooperative
    controls and payoffs. Remark 1 assumes that both solutions stay in the control sets at every
    node.
*   **Definition 3 and (23).** The PoA is the ratio of the maximal total payoff to the total
    payoff at the Nash equilibrium, in a problem of profit maximisation. With identical players
    this becomes `J_j(x*,u*) / J_j(x^N,u^N)`. The text notes that the PoA is at least 1 only when
    both payoffs are nonnegative. The equilibrium is unique, so the PoA equals the PoS.
*   **Section 4: the pollution example.** Emissions `u_j ∈ R_+` and a stock that decays at the
    random rates `δ1` and `δ2`. Revenue is Cournot, `u_j(α − γ Σ u_i)`, so emissions interact in
    the revenue ("We suppose the presence of an interaction term", Remark 5). Damage is linear,
    `κ x`.
*   **Theorem 3.** Under the sufficient condition `α > m² ρ κ Δ(0)` (Remark 6, which ensures
    interior solutions and a positive Nash payoff), it gives the PoA in closed form, (35). It
    also gives lower and upper bounds, (36), with the lower bound equal to the PoA of the one-shot
    game.
*   **Proposition 1.** An analytic sensitivity analysis, proved in Appendix 5.2. The PoA and its
    bounds strictly increase in `T`, `m`, `κ` and the discount factor, strictly decrease in `α`,
    and do not depend on `γ`. Their limit as `T → ∞` is finite.
*   **Section 5.** "In the particular case of a linear-state structure, everything can be
    characterized analytically, without specifying the parameter numerical values." Numerical
    simulations are mentioned only as future work, for linear-quadratic games.
*   **What the text does not have.** No table, figure or numerical computation. No upper bound on
    emissions that binds; it assumes interior solutions throughout. No case of the pollution
    model without interaction in the revenue. No ratio of costs. No continuous-time model, and no
    value `n²/(2n-1)` or `(2n²-2n+1)/n²`. The text does not cite Petrosjan and Zaccour (2003).

**What the unit says about it, and how that compares with the text.**

*   **`sources.json`, bibliographic data.** Authors, title, venue (EJOR), DOI: right. The year
    2017 is not contradicted: the manuscript's "please cite" line says "(2016)", which is the
    online year. I cannot check volume 258(2) or pages 790-800 from the manuscript. The text does
    not contradict them.
*   **`sources.json`, note.** "Analytic price of anarchy, with lower and upper bounds, in a
    linear-state pollution game on an event tree": consistent with Theorem 3 and (36). Strictly,
    the general game is a linear-state game on an event tree, and pollution is its illustration.
    "may contain the interior ratio of this claim as a special case": the text settles this
    hedge in the negative. Its closed forms are for a discrete-time game on a tree. Its explicit
    PoA (35) is a ratio of profits in a Cournot model with interacting revenues. It does not give
    `q_n = (2n²-2n+1)/n²`, and the continuous-time model of [PZ03] is not an instance of its
    theorems. This is not a contradiction, because the note only says "may".
*   **`sources.json`, empty `uses`.** Right. The claim relies on nothing in this text.
*   **`claim.md`, Baseline, lines 96-108.**
    *   "coauthored by an author of [PZ03]": right (Zaccour).
    *   "a linear-state dynamic game played over an event tree, in discrete time and with
        uncertainty": right (Section 2).
    *   "the price of anarchy, defined there through the ratio of a player's cooperative to
        noncooperative outcome": right (abstract, (23)).
    *   "is derived analytically, with lower and upper bounds": right (Theorem 3, (35), (36)).
    *   **"and studied numerically on a pollution control model, with and without economic
        interaction between the players" (lines 101-102): contradicted by the text, on two
        counts.**
        *   The study of the pollution model is analytic, not numerical. It consists of Theorem 3,
            Proposition 1 and their proofs. Section 5 says everything is characterised "without
            specifying the parameter numerical values". There is no numerical computation in the
            paper.
        *   The pollution model has economic interaction only: a Cournot revenue with a common
            price. Remark 5 contrasts it with the "usual assumption" of revenue that depends on
            own emissions only, and the text treats no such case. Setting `γ = 0` does not
            recover that case, because `C1` must be negative definite.

        The sentence may describe the abstract of the 2016 working paper (GERAD G-2016-15), which
        `review_literature.md` line 47 quotes and which this recheck could not read. In
        `claim.md`, though, it is said of [PSZ17], the EJOR article, and that article's text
        does not bear it out.
    *   "It is a different model (discrete time, an event tree, and its own payoffs)": right.
    *   "it is unknown whether it treats emission bounds that bind, or gives a ratio such as `q_n`
        or `r_n` as a function of `n`": now settled. It treats no binding bounds: it assumes
        interior solutions (Remarks 1 and 6). It gives a PoA as a function of `m` for its own
        Cournot model, (35), but not `q_n` or `r_n`.
    *   The conditionals "If it gives `q_n` ... / if it gave `n²/(2n-1)` or the unboundedness,
        parts 1, 2 and 6 would be known": their antecedents are false. The text gives neither
        value. It does not give the unboundedness for [PZ03]'s model either. Its own PoA grows
        without bound only as `α` falls to `m² ρ κ Δ(0)`, where the Nash profit tends to zero.
        That is a different model and quantity.
*   **`claim.md` line 108 ("apart from what [PSZ17] may contain") and Sources (lines 121-123, "abstract
    only ... unverified").** These describe the state of reading at the time and are not
    contradicted. The text contains no ratio of [PZ03]'s noncooperative to cooperative cost.
*   **`summary.md`, lines 32-35.**
    *   "derives a price of anarchy analytically in a discrete-time linear-state pollution game
        on an event tree": consistent with the text.
    *   "only its abstract could be read, so whether it treats binding emission bounds is
        unknown": a statement of what was read, not contradicted. The text settles the question:
        it does not treat binding emission bounds.
*   **`review_literature.md`, lines 41-50.**
    *   The bibliographic data agree with the text.
    *   The description of the working paper's abstract ("with and without economic
        interaction") is about the GERAD page, not this text, so this recheck cannot contradict
        it. The EJOR text contains only the case with interaction.
    *   "The IDEAS abstract defines the PoA as the ratio of a player's cooperative to
        noncooperative outcome": matches the abstract printed in the manuscript.
    *   "Whether it has emission bounds that bind, or a closed form in `n`, I cannot tell": the
        text settles this. It has no binding bounds, and a closed form in `m` only for its own
        Cournot model.
*   **`review.md`.**
    *   "an analytic PoA with bounds in a linear-state pollution game on an event tree":
        consistent with the text.
    *   The Unverified-sources entry says "Its abstract describes an analytically derived PoA
        with parameter bounds and a sensitivity analysis, in a discrete-time model on an event
        tree, with nothing about bounds on emissions": consistent with the text.
    *   The two possibilities that entry raised do not occur. The text gives no closed form of
        which `q_n` is a special case, and it gives neither `n²/(2n-1)` nor the unboundedness
        for [PZ03]'s model. The review's "moderate" confidence that the paper does not anticipate
        the claim is confirmed.
    *   The Source-checks row is consistent with the text, as far as the manuscript can show.
*   **`result.json`.** The `unverified_sources` entry cites this text with the right authors,
    title, venue and DOI. The `title` and `claim` say nothing about it.

**What is wrong.** `claim.md` lines 101-102 say that [PSZ17] "studied numerically on a pollution
control model, with and without economic interaction between the players". The EJOR text studies
its pollution model analytically only (Theorem 3, Proposition 1, Section 5). It treats only the
case with economic interaction, a Cournot revenue (Section 4, Remark 5). A correct wording
would be: "and analysed, with an analytic sensitivity analysis of the PoA and its bounds, on a
pollution control model with Cournot interaction between the players' revenues". This changes
nothing in the unit's baseline: the text contains neither the claim's bound nor its interior
value, and it treats no binding emission bounds.

## Read in full

*   "Price of anarchy in a linear-state stochastic dynamic game": notes/sources/pollution_shapley/parilina-sedakov-2017.pdf (the accepted manuscript, DOI 10.1016/j.ejor.2016.09.025)

RECHECK: INCONSISTENT
