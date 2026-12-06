# Recheck of `minimax_shapley_shift` against two texts its review could not read

Run `20261206T194920Z-reviewer-claude-code-6599`. I read both PDFs in full from
`notes/sources/pollution_shapley/`, text pulled out with `pdftotext`. Then I went through every
place in the unit that says something about either source: `claim.md`, `summary.md`,
`evidence.md`, `result.json`, `sources.json`, `review_literature.md`, `review.md`,
`response.md`, the claim JSON and the Lean statement file. Neither the Lean statement file nor
the claim JSON names either source. (The Marova named in `MinimaxShapleyShift.lean` is a
co-author of [GMG20], not of the 2020 Mathematics paper.) `claim.md` and `summary.md` cite
neither source. They only list both under unverified sources.

## G. Zaccour, "Computation of Characteristic Function Values for Linear-State Differential Games", JOTA 117(1) (2003) 183-194

### What the unit says of it

*   `sources.json`: the title, the venue "Journal of Optimization Theory and Applications
    117(1), pages 183-194", the year 2003, the DOI 10.1023/A:1023612725533 and the sole author
    G. Zaccour. Note: the abstract "says two definitions of the characteristic function
    coincide in linear-state games, without naming them in the abstract". `uses: []`.
*   `review_literature.md`, item 7: it is about "how to compute characteristic function values
    in linear-state games. Not about the α/δ comparison of Shapley values, as far as the
    abstract says."
*   `review.md`, Unverified sources, and `summary.md` / `result.json`, `unverified_sources`:
    the abstract says the characteristic functions "coincide under two different definitions
    of the strategic strength of coalitions" in linear-state games. The review argues that the
    two are "almost certainly [PZ03]'s third option (Nash between the coalition and individual
    outsiders, γ) and its own (δ), which coincide when strategies are dominant". It adds that
    if they were the von Neumann-Morgenstern and Nash-outsider functions, the claim would
    contradict the paper in its own model, and that neither option touches the claim.
*   `evidence.md`: the paper was one of the search topics, and nothing more is said of it.

### What the text says

*   Bibliographic data: JOTA Vol. 117, No. 1, pp. 183-194, April 2003. The title and the sole
    author, G. Zaccour (GERAD and HEC Montréal), match the record. The abstract matches the
    quoted words.
*   The two definitions are given in Section 2, eqs. (8)-(11).
    *   The "equilibrium approach" `ûE(K)`: a Nash equilibrium between coalition `K` and the
        left-out players acting one by one.
    *   The "optimization approach" `û*(K)`, which it credits to Petrosjan and Zaccour (its
        Ref. 1, [PZ03]): the left-out players are fixed at their fully noncooperative Nash
        controls, and `K` optimises.
    *   Proposition 3.1 shows `uE(K, t) = u*(K, t)` for every `K`, and so `ûE = û*`, in
        linear-state games with no interaction between controls (assumption (3)), under
        "Assuming an interior solution". The proof: the costates are constants
        (`λ_K = Σ_{i∈K} a_i/(ρ+δ)`), so each first-order condition depends only on the player's
        own control, and the outsiders' equilibrium controls do not depend on `K`.
*   On the von Neumann-Morgenstern option, Section 2, last paragraph: "Yet another option is to
    adopt the von Neumann and Morgenstern definition of the characteristic function and suppose
    that LOP form an anticoalition whose objective is to maximize the cost of coalition K."
    The paper sets it aside as lacking credibility in environmental problems. It computes
    nothing on it.
*   The paper computes no Shapley value and compares no imputations. Example 3.1 is a pollution
    model (`f = Σ u_l`, absorption `δ`, `g_i = (b_i/2)(u_i - ū_i)² + c_i Σ u_l`,
    `0 ≤ u_i ≤ ū_i`). It computes `û*` only under the interior assumption and never treats a
    binding bound.

### Agreement

The unit's statements agree with the text:

*   The bibliographic record is right.
*   The note's account of the abstract is right.
*   The review guessed which two definitions coincide: Nash between the coalition and the
    individual outsiders, versus [PZ03]'s Nash-outsider optimisation. The text confirms the
    guess.
*   The text confirms the other statements too. The paper does not compare α and δ Shapley
    values, does not compute the von Neumann-Morgenstern function, and so does not touch the
    claim.
*   "Coincide when strategies are dominant" is a fair summary of the proof's mechanism: costates
    that do not depend on the state, and first-order conditions in each player's own control
    only. The text adds two conditions the review did not name: interior solutions and
    assumption (3). The unit's statement does not need either, so this contradicts nothing.
*   The text bears out `claim.md`'s statement that no source treats [PZ03]'s model with a
    binding emission bound. Example 3.1 assumes an interior solution.

## E. Marova, E. Gromova, P. Barsuk and A. Shagushina, "On the Effect of the Absorption Coefficient in a Differential Game of Pollution Control", Mathematics 8 (2020) 961

### What the unit says of it

*   `sources.json`: the authors, the title, the venue "Mathematics 8(6), article 961", the year
    2020 and the DOI 10.3390/math8060961. The note says it is an "n players, absorption,
    prescribed duration, no discounting" model, with "four characteristic functions computed
    under conditions that keep controls interior" and "no Shapley comparison found in that
    part". It is cited as related work, not as a bound or a question, with `uses: []`.
*   `evidence.md`, Literature searches: "It computes the same four characteristic functions
    with absorption, under conditions that keep controls interior, and compares no Shapley
    values in the part read in round 1". Whether the unread part compares Shapley values "is
    unknown". It does not treat [PZ03]'s model with a binding emission bound.
*   `review_literature.md`, item 5: an n-player pollution game with prescribed duration and an
    absorption coefficient, in which "several characteristic functions [are] constructed and
    compared". It "may contain the analogue of item 1's Proposition 4.4 with absorption" and
    has "probably interior controls". Confidence that it contains the claim's formula with
    binding bounds: low.
*   `review.md`, Unverified sources: as above. Equality of the Shapley values there would be
    the interior half of the claim in a different model, a finite-horizon, undiscounted one.
    The review thinks a closed form of the gap with binding bounds unlikely.
*   `response.md`: "in the part read, its controls are interior", and it is not [PZ03]'s model
    with a binding bound.

### What the text says

*   Bibliographic data: *Mathematics* 2020, 8, 961, doi:10.3390/math8060961, published 12 June
    2020. The authors and the title are as in the record. The PDF does not print the issue
    number. Nothing in it contradicts "8(6)" for a June 2020 issue. The abstract matches the
    unit's account.
*   The model, Section 4:
    *   `n ≥ 2` players, open-loop, `u_i ∈ [0, b_i]`, on the prescribed interval `[t0, T]`.
    *   Stock `ẋ = Σ u_i` (Section 4.1), or `ẋ = Σ u_i - δx` with `δ > 0` (Section 4.2,
        eq. (16)).
    *   Payoff `∫ ((b_i - u_i/2) u_i - d_i x) dt`, with no discounting.
    *   The "regularity constraints" `(T - t0) ≤ b_i / D_N` "guarantee that `u_i(t) ≥ 0`".
        The paper assumes them throughout Section 4.2 ("all additional regularity
        constraints defined above are satisfied").
*   It computes the α- (maxmin, von Neumann-Morgenstern), δ- ([PZ03], its Ref. 7), ζ- and
    η-characteristic functions in closed form, (11)-(14) and (17)-(20), and Appendix B.
    *   They are superadditive (Appendix C).
    *   It states the orderings (15) and the identity `V^δ + V^ζ = V^η + V^α`.
    *   Theorem 1: all four tend to `B̃_S Δ/2` as `δ → ∞`.
    *   Section 5 has numerical plots for three Irkutsk enterprises.
*   It computes no Shapley value and compares none. "Shapley value" appears only in the
    introduction, in a list of cooperative solutions in Section 4.1, and in the references.
    There is no analogue of [GMG20], Proposition 4.4, in it.
*   Binding bounds: Proposition 1 (Section 3, one player) treats the case where the optimal
    control would be negative and is cut off at zero up to a switch time `t̄`. That is a
    single-player optimal control problem, not the game. In the game the regularity
    constraints rule this case out.
*   In the α- and ζ-functions the outsiders play `u_j = b_j`, (A3) and (A6), the upper end of
    their control set. This is the same corner as the claim's outsiders, who emit `ē_j`.

### Agreement

The unit's statements agree with the text:

*   The bibliographic record and the abstract are right.
*   The note's account is right: n players, absorption, prescribed duration, no discounting,
    and the same four characteristic functions as [GMG20] (its Ref. 23).
*   "No Shapley comparison" is right for the whole text, not only for the half read in
    round 1. So the open point that `evidence.md` and both reviews left, whether the unread
    part compares Shapley values, is settled: it does not. That is no contradiction, because
    the unit only called it unknown or possible.
*   "Under conditions that keep controls interior" is right for what the unit means by it. The
    conditions keep the optimising controls (Nash, cooperative and the coalition's best
    replies) nonnegative, so no lower bound binds. They are strictly below `b_i` for `t < T`.
    The outsiders' worst-case controls in α and ζ sit at the upper bound `b_j`, as they do in
    the claim's model. Read word for word, "interior" is loose for those controls. But the
    unit uses the word to mean that no bound cuts off an optimising control, and in that sense
    it is right.
*   The text confirms `claim.md`'s statement that no source treats [PZ03]'s model with a binding
    emission bound: different model, finite horizon, no discounting, lower bound never binding
    in the game.
*   The reviews' conclusion that the paper does not contain the claim's closed form or its "if
    and only if" is confirmed: the paper contains neither. That supports the grade the review
    gave, which this recheck does not revisit.

## What is wrong

Nothing the unit says of either source is contradicted by its text. A precision that is not a
contradiction: the phrase "conditions that keep controls interior" is accurate for the
optimising controls, while the outsiders' maxmin controls in the α- and ζ-functions sit at the
upper bound `b_j`.

## Read in full

*   "Computation of Characteristic Function Values for Linear-State Differential Games":
    notes/sources/pollution_shapley/zaccour-2003.pdf
*   "On the Effect of the Absorption Coefficient in a Differential Game of Pollution Control":
    notes/sources/pollution_shapley/marova-gromova-2020.pdf

RECHECK: CONSISTENT
