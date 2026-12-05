# Literature search of the Reviewer (round 2)

Written before reading anything in `results/minimax_shapley_shift/` but `claim.md`, and before
`domains/pollution_shapley/frontier.md`, which I did not open. Run
`20261203T224945Z-reviewer-claude-code-d9c7`. This file replaces the one of round 1; I did not
read that one before writing this.

## Question searched

In the model of Petrosjan and Zaccour (2003), [PZ03] (linear damage `π S`, quadratic cost of
abatement, absorption `δ`, discount `ρ`, emissions in `[0, ē_i]`, infinite horizon), how does the
Shapley value on the von Neumann-Morgenstern (α, maxmin) characteristic function compare with the
Shapley value on [PZ03]'s Nash-outsider (δ) characteristic function? Under other names: α- vs
δ-characteristic function, maxmin vs "friendly" characteristic function, linear-state
cooperative differential games, characteristic functions with negative externalities.

Queries (web search): the α/δ comparison in linear-state pollution games; Reddy and Zaccour's
"friendly computable characteristic function"; follow-ups of [PZ03] with maxmin characteristic
functions, absorption and emission bounds; Zaccour (2003) on characteristic functions of
linear-state games; Gromova and co-authors (St. Petersburg school), who wrote most of the work
comparing characteristic functions in pollution games.

## What I read, and what it says

1.  **E. Gromova, E. Marova, D. Gromov, "A substitute for the classical Neumann-Morgenstern
    characteristic function in cooperative differential games", arXiv:1907.07528v1 (2019);
    related DOI 10.3934/jdg.2020007 (given on the arXiv page).** Read in full (arXiv PDF, text
    extracted). Section 4: `ẋ = Σ u_i`, `u_i ∈ [0, b_i]`, payoff `∫_{t0}^T (b_i u_i - u_i²/2 -
    d_i x) dt`, no discount, finite horizon, with the regularity condition (15)
    `b_i ≥ D_N (T - t0)` that keeps every optimal control interior (stated in Appendix 2).
    (20) and (21) give `V^δ(S) - V^α(S) = (1/3) D_{N∖S} D_S (T - t)³`. Proposition 4.4:
    `Sh^α_i = Sh^δ_i` (and `Sh^ζ_i = Sh^η_i`); the proof pairs `S` with `(N∖S) ∪ {i}`.
    Appendix 2 also notes α = β here, since the controls of the coalition and its complement are
    decoupled. [PZ03] is reference [23], the origin of the δ-characteristic function.
    In terms of the claim's sketch: the difference is `Σ_{i∈S} Σ_{j∉S} c_ij` with
    `c_ij ∝ d_i d_j`, symmetric, so the Shapley values coincide. This is the closest prior
    result: same question, same structure, a different model, and only the interior case.
2.  **E. Gromova, K. Plekhanova, "A differential game of pollution control with participation of
    developed and developing countries", Contributions to Game Theory and Management 8 (2015)
    64-83.** Read in full (PDF from gametheory.spbu.ru, text extracted). Two players (and a
    three-player section), the Masoudi-Zaccour model: `Ṡ = µ(u_1 + u_2) - δ S`,
    `u_i ∈ [0, α_i]`, revenue `α_i u_i - u_i²/2`, damage convex in `S`, exponentially
    distributed random duration (rate `λ`), discount `ρ`, the developing country's cost evolving
    in time. The developing country's control reaches the boundary of `[0, α_2]` after a time
    `t*` (Section 2.1). Section 2.4 builds three characteristic functions: maxmin (14),
    [PZ03]'s Nash-outsider (15), and Petrosyan-Gromova's (16), computes the Shapley value on
    each "but these are not shown here for the reason of the very big volume of formulas", and
    Section 2.6 compares them only by plots (Figs. 4-9): the payoffs are "very similar" but not
    equal, (15) giving the largest and (16) the smallest. No closed form, no general statement;
    the model differs from [PZ03] (time-dependent costs, random horizon, two players).
3.  **E. V. Gromova, E. V. Marova, "On the characteristic function construction technique in
    differential games with prescribed and random duration", Contributions to Game Theory and
    Management 11 (2018) 53-65.** Read in full (PDF, text extracted). The model of item 1 with
    three players, without absorption, with regularity constraints keeping controls interior;
    α-, δ-, ζ- and the new η-characteristic functions. It computes no Shapley value (the word
    appears only in the references).
4.  **E. V. Gromova, A. V. Tur, P. I. Barsuk, "A pollution control problem for the aluminum
    production in Eastern Siberia: differential game approach", arXiv:2005.08260 (2020).** Read
    through a fetch agent (ar5iv HTML, whole text). `ẋ = Σ u_i - δ x`, finite horizon, no
    discount, `u_i ∈ [0, b_i]`; only the η-characteristic function; Shapley values numerical.
    No comparison of characteristic functions.
5.  **E. Marova, E. Gromova, P. Barsuk, A. Shagushina, "On the effect of the absorption
    coefficient in a differential game of pollution control", Mathematics 8(6) (2020) 961,
    https://doi.org/10.3390/math8060961.** Not read: mdpi.com refuses automated fetches, and no
    other host has the text. Metadata and the abstract (through Crossref, RePEc and the SPbU
    portal, read by a fetch agent): an n-player pollution game with prescribed duration and an
    absorption coefficient; several characteristic functions constructed and compared. It may
    contain the analogue of item 1's Proposition 4.4 with absorption. By the abstract it has a
    finite horizon, and by the pattern of items 1 and 3 probably interior controls; if so it
    would be the interior case of the claim in a finite-horizon model, which item 1 already
    shows the pattern of. Confidence that it contains the claim's formula with binding bounds:
    low, but not checked.
6.  **P. V. Reddy, G. Zaccour, "A friendly computable characteristic function", Mathematical
    Social Sciences 82 (2016) 18-25, DOI 10.1016/j.mathsocsci.2016.03.008.** Abstract only
    (RePEc). The δ-characteristic function is superadditive, with a nonempty core contained in
    the γ-core, under Chander-Tulkens conditions. Nothing on comparing Shapley values with the α
    characteristic function.
7.  **G. Zaccour, "Computation of characteristic function values for linear-state differential
    games", JOTA 117 (2003), DOI 10.1023/A:1023612725533.** Abstract only (RePEc, GERAD
    G-2002-19): how to compute characteristic function values in linear-state games. Not about
    the α/δ comparison of Shapley values, as far as the abstract says.
8.  **[PZ03] itself** (JEDC 27(3) 381-398, DOI 10.1016/S0165-1889(01)00053-7). Bibliographic
    data confirmed (RePEc); full text not reread in this round (ScienceDirect).

## The standard argument

The Shapley value of a game `w(K) = Σ_{i∈K} Σ_{j∉K} c_ij` is `½ Σ_j (c_ij - c_ji)`, by
linearity: for one pair `(a, b)`, `w(K) = c_ab` iff `a ∈ K`, `b ∉ K`, so `a` gets `c_ab/2`
(it is pivotal when it arrives before `b`) and `b` gets `-c_ab/2`. In linear-state games the
coalition's cost is affine in the stock and the outsiders' emissions enter it only through the
damage term, so the outsiders' worst choice is a constant (maximal emission), independent of
what the coalition does; the α and β functions coincide (item 1, Appendix 2) and
`v^M - v` is of this pairwise form. Any reader of item 1 can do this computation for [PZ03]'s
model. The claim's content beyond it is (a) doing it in [PZ03]'s model with absorption,
discounting and an infinite horizon, (b) keeping the emission bounds, which break the symmetry
`c_ij = c_ji` that item 1's interior case has, and (c) the exact if-and-only-if.

## Strongest baseline found

Item 1 (Proposition 4.4): equality of the α and δ Shapley values in a linear-state pollution
game with interior controls. Item 2: a numerical instance where they differ, in a different
model with a binding bound. No source I could read gives the closed form of the difference in
[PZ03]'s model, nor a characterisation of when it vanishes. Item 5 is the one unread source that
could come close.
