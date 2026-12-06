# Recheck of `minimax_shapley_shift` against two texts its review could not read

Run `20261206T212339Z-reviewer-claude-code-f1ac`. I read both PDFs in
`notes/sources/pollution_shapley/` in full. I pulled the text out with `pdftotext -layout` and
checked garbled formulas against the layout. Then I looked for every place in the unit that says
something about either source: `claim.md`, `summary.md`, `evidence.md`, `result.json`,
`sources.json`, `review_literature.md`, `review.md`, `review_refutation.md`, `response.md`, the
claim JSON `domains/pollution_shapley/claims/minimax_shapley_shift.json` and the statement file
`lean/LoopGT/Domains/PollutionShapley/Claims/MinimaxShapleyShift.lean`.

*   Neither the claim JSON, the Lean statement file nor `claim.md` cites either source. The
    "E. Marova" in the Lean file's docstring is the co-author of [GMG20], a different paper.
*   `summary.md` and `result.json` name both only under unverified sources.
*   The unit's statements about the two papers are in `sources.json`, `evidence.md`,
    `review_literature.md`, `review.md` and `response.md`.

## G. Zaccour, Computation of characteristic function values for linear-state differential games, JOTA 117(1) (2003) 183-194

### What the unit says of it

*   `sources.json` gives:
    *   the sole author G. Zaccour, the title, the venue "Journal of Optimization Theory and
        Applications 117(1), pages 183-194", the year 2003 and the DOI 10.1023/A:1023612725533;
    *   `read: abstract` and `uses: []`;
    *   the note: the abstract "says two definitions of the characteristic function coincide in
        linear-state games, without naming them in the abstract".
*   `review_literature.md`, item 7: the paper is about how to compute characteristic function
    values in linear-state games, and is "not about the α/δ comparison of Shapley values, as far
    as the abstract says".
*   `evidence.md`, "Literature searches": the paper is one of the search topics, and nothing
    more.
*   `review.md`:
    *   Source checks: the record is "right as far as the abstract and the RePEc data go".
    *   Unverified sources: the abstract quote "characteristic functions coincide under two
        different definitions of the strategic strength of coalitions".
    *   The review's argument: if the two were the von Neumann-Morgenstern and the Nash-outsider
        functions, the claim would contradict the paper in its own model. So they are "almost
        certainly" the Nash equilibrium between the coalition and the individual outsiders, and
        [PZ03]'s own function (δ), "which coincide when strategies are dominant". Neither
        touches the claim.

### What the text says

*   Bibliographic data: the header reads "JOURNAL OF OPTIMIZATION THEORY AND APPLICATIONS:
    Vol. 117, No. 1, pp. 183–194, April 2003". The title and the sole author, G. Zaccour (GERAD
    and HEC Montréal), are as in the record. The abstract contains the quoted words.
*   Section 2 defines the two characteristic functions.
    *   The "equilibrium approach" `ûE(K)`, (8)-(9): the value of `K` at a Nash equilibrium of the
        game between `K` and the left-out players acting individually.
    *   The "optimization approach" `û*(K)`, (10)-(11), which the paper credits to Petrosjan and
        Zaccour (Ref. 1, [PZ03]): `K` optimises while the left-out players are fixed at their
        fully noncooperative Nash controls.
*   The last paragraph of Section 2 names two more options and computes neither.
    *   The Nash equilibrium between `K` and `N∖K` as two players is not subadditive (Ref. 14).
    *   On the von Neumann-Morgenstern function, with `N∖K` as an anticoalition that maximises
        the cost of `K`: "In the context of environmental problems, this approach may lack
        credibility".
*   Proposition 3.1: `uE(K, t) = u*(K, t)` for every `K ⊆ N`, and so `ûE = û*`.
    *   It holds in the class (1)-(3): one state, `ẋ = f(u) - δx`, cost `g_i(u) + a_i x`, and no
        cross-derivatives of `f` or `g_i` in the controls, (3).
    *   The proof begins "Assuming an interior solution". The costates are the constants
        `Σ_{i∈K} a_i/(ρ+δ)` and `a_j/(ρ+δ)`. So each first-order condition depends only on the
        player's own control, and the outsiders' equilibrium controls do not depend on `K`.
*   Example 3.1 is a pollution model: `f = Σ u_l`, `g_i = (b_i/2)(u_i - ū_i)² + c_i Σ u_l`,
    `0 ≤ u_i ≤ ū_i`. It computes `û*` "Assuming an interior solution" and never treats a binding
    bound.
*   The paper computes no Shapley value and compares no imputations. Section 4 leaves open how
    far the two approaches differ in other games.

### Comparison

Nothing that the unit says of this paper is contradicted by the text.

*   The bibliographic record is right. The note's account of the abstract is right.
*   `review_literature.md`'s description is right: the paper computes characteristic function
    values and has no α/δ Shapley comparison.
*   The review guessed which two definitions coincide. The text confirms the guess: the Nash
    equilibrium against individual outsiders, and [PZ03]'s Nash-outsider optimisation.
*   "Coincide when strategies are dominant" fairly describes the mechanism of the proof:
    first-order conditions that depend only on the player's own control and not on the state.
    The text adds two conditions that the review did not name, an interior solution and (3).
    The unit does not rely on the paper, so this is a precision, not a contradiction.
*   The review's argument that the two cannot be the von Neumann-Morgenstern and the
    Nash-outsider functions is borne out: the text names the von Neumann-Morgenstern function
    only as an option it sets aside.
*   Example 3.1 assumes an interior solution. This is consistent with `claim.md`'s statement
    that no source treats [PZ03]'s model with a binding emission bound.

## E. Marova, E. Gromova, P. Barsuk and A. Shagushina, On the effect of the absorption coefficient in a differential game of pollution control, Mathematics 8(6) (2020) 961

### What the unit says of it

*   `sources.json` gives:
    *   the four authors, the title, the venue "Mathematics 8(6), article 961", the year 2020 and
        the DOI 10.3390/math8060961;
    *   `read: abstract` and `uses: []`;
    *   the note: "n players, absorption, prescribed duration, no discounting, four characteristic
        functions computed under conditions that keep controls interior, no Shapley comparison
        found in that part" (the part read in round 1).
*   `evidence.md`, "Literature searches": the paper computes "the same four characteristic
    functions with absorption, under conditions that keep controls interior". It compares no
    Shapley values in the part read in round 1. Whether the rest does "is unknown". It does not
    treat [PZ03]'s model with a binding emission bound.
*   `review_literature.md`, item 5:
    *   an n-player pollution game with a prescribed duration and an absorption coefficient, in
        which several characteristic functions are "constructed and compared";
    *   it "may contain the analogue of item 1's Proposition 4.4 with absorption";
    *   "by the abstract it has a finite horizon", and "probably interior controls";
    *   low confidence that it contains the claim's formula with binding bounds.
*   `review.md`, Unverified sources:
    *   It may hold the analogue of [GMG20], Proposition 4.4, with absorption, and its controls
        are kept interior.
    *   Equal Shapley values there would be the interior half of the claim in a different,
        finite-horizon, undiscounted model.
    *   A closed form of the gap with binding bounds is "unlikely".
*   `response.md`: "In the part read, its controls are interior". It is not [PZ03]'s model with
    a binding bound.

### What the text says

*   Bibliographic data: "Mathematics 2020, 8, 961; doi:10.3390/math8060961", published 12 June
    2020. The authors and the title are as in the record. The PDF prints no issue number, and
    nothing in it contradicts issue 6 for a paper published in June. The abstract says that the
    paper computes "a number of characteristic functions" for a game with a prescribed duration
    "and compare[s] their properties".
*   Section 4.1, the game without absorption:
    *   `n ≥ 2` players, open-loop controls `u_i ∈ [0, b_i]` on `[t0, T]`, stock `ẋ = Σ u_i`;
    *   payoff `∫ ((b_i - u_i/2) u_i - d_i x) dt`, with no discounting;
    *   the regularity constraints `(T - t0) ≤ b_i/D_N`, which "guarantee that `u_i(t) ≥ 0`".
    *   The α-, δ-, ζ- and η-characteristic functions (11)-(14) are taken from its Ref. [23],
        which is [GMG20], with their orderings (15).
*   Section 4.2, the game with absorption: `ẋ = Σ u_i - δx` with `δ > 0`, (16).
    *   "we assume that all additional regularity constraints defined above are satisfied".
    *   The paper derives the four functions (17)-(20) in Appendix B and proves them
        superadditive in Appendix C.
    *   It shows `V^δ + V^ζ = V^η + V^α`.
    *   Theorem 1: all four tend to `B̃_S Δ/2` as `δ → ∞`.
    *   The α-function is the maxmin one, with [PZ03] (Ref. 7) as the origin of the δ-function.
*   Section 5 plots the characteristic functions of three Irkutsk enterprises.
*   The paper computes no Shapley value and compares none. "Shapley" appears only in the
    introduction, in a list of solution concepts in Section 4.1 and in the references. There is
    no analogue of [GMG20], Proposition 4.4.
*   Binding bounds:
    *   Proposition 1 (Section 3) treats one player alone, whose control can be cut off at zero
        up to a switch time `t̄`. It is not the game.
    *   In the game the regularity constraints keep the optimising controls (Nash, cooperative,
        the coalition's best reply) in `[0, b_i]`.
    *   In the α- and ζ-functions the outsiders play `u_j = b_j`, (A3) and (A6), the upper end
        of their control set.

### Comparison

Nothing that the unit says of this paper is contradicted by the text.

*   The bibliographic record and the account of the abstract are right.
*   The model is as the note, `evidence.md` and `review_literature.md` describe it: n players,
    absorption, prescribed duration (finite horizon) and no discounting. The same four
    characteristic functions as [GMG20] are computed.
*   "No Shapley comparison" holds for the whole text, not only for the part read in round 1.
    The unit left open whether the unread part compares Shapley values ("unknown", "may contain
    the analogue"). The text settles that it does not. A hedge that turned out negative is not a
    contradiction.
*   The unit says "conditions that keep controls interior". That is right for the optimising
    controls, which is what the unit means: no bound cuts off a Nash, cooperative or
    best-reply control. Two precisions:
    *   The paper itself says only that the constraints guarantee `u_i ≥ 0`. The controls reach
        `b_i` at `t = T` and can reach 0 at `t0` when the constraint holds with equality.
    *   The outsiders' maxmin controls in α and ζ sit at the upper bound `b_j`, as the
        outsiders' do in the claim's `v^M`.

    Neither precision changes what the unit concludes from the paper.
*   The text confirms `claim.md`'s statement that no source treats [PZ03]'s model with a binding
    emission bound. The model is different and has a finite horizon, and no bound cuts off an
    optimising control in the game.
*   The reviews concluded that the paper does not contain the claim's closed form or its "if and
    only if". The text confirms it: it contains neither.

## What is wrong

Nothing. No statement of the unit about either source is contradicted by its text. The two
precisions above are not errors:

*   Zaccour's coincidence result also assumes interior solutions and no interaction between
    controls.
*   In Marova et al. "interior" holds for the optimising controls, while the outsiders' maxmin
    controls sit at the upper bound.

## Read in full

*   G. Zaccour, *Computation of characteristic function values for linear-state differential games*, Journal of Optimization Theory and Applications 117(1) (2003) 183-194, https://doi.org/10.1023/A:1023612725533.
*   E. Marova, E. Gromova, P. Barsuk and A. Shagushina, *On the effect of the absorption coefficient in a differential game of pollution control*, Mathematics 8(6) (2020) 961, https://doi.org/10.3390/math8060961.

RECHECK: CONSISTENT
