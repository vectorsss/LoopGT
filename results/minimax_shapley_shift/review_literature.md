# Literature search of the Reviewer: `minimax_shapley_shift`

Written before reading `evidence.md`, `summary.md`, `sources.json`, the proof or
`domains/pollution_shapley/frontier.md`. I had read only `claim.md` and the claim unit.

## Question

In the model of Section 5 of Petrosjan and Zaccour (2003) (stock `Ṡ = Σ e_j - δS`, discount `ρ`,
quadratic abatement cost, linear damage `πS`, emissions in `[0, ē_i]`), how does the Shapley value
on the von Neumann-Morgenstern (α, maxmin) characteristic function compare with the Shapley value
on the Petrosjan-Zaccour (δ, Nash outsiders) characteristic function, in particular when the
emission bound binds at the Nash equilibrium?

## Searches

Web searches (standard mode) on: Petrosjan Zaccour pollution Shapley characteristic function
minimax/α/δ comparison; Gromova Marova Gromov substitute for the Neumann-Morgenstern
characteristic function; α β γ δ characteristic functions in pollution differential games and
Shapley value; Zaccour 2003 linear-state characteristic function computation; Reddy and Zaccour
friendly computable characteristic function; "Shapley value does not depend on the choice of
characteristic function" in linear-state games.

## What I read and what it says

1.  **E. Gromova, E. Marova, D. Gromov, "A substitute for the classical Neumann-Morgenstern
    characteristic function in cooperative differential games"**, arXiv:1907.07528 (read in full
    through https://ar5iv.labs.arxiv.org/html/1907.07528; the arXiv text names no journal).
    Model: `ẋ = Σ u_i`, finite horizon `[t0, T]`, no discounting, no absorption, `u_i ∈ [0, b_i]`,
    payoff `∫ (b_i u_i - u_i²/2 - d_i x)`, regularity (15) `b_i ≥ D_N (T - t0)` so that all
    optimal controls are admissible (no bound binds). Defines α, β, δ, ζ, η characteristic
    functions; closed forms (20)-(23) give `V^δ(S) - V^α(S) = (1/3) D_S D_{N∖S} (T-t)³`.
    Proposition 4.4: `Sh^α = Sh^δ` and `Sh^ζ = Sh^η`; the proof pairs `S` with `(N∖S) ∪ {i}`.
    The paper says such symmetry "does not need to hold in general". This is the closest prior
    result: equality of the two Shapley values with interior controls in a different model.
2.  **E. Marova, E. Gromova, P. Barsuk, A. Shagushina, "On the effect of the absorption
    coefficient in a differential game of pollution control"**, Mathematics 8(6) (2020) 961,
    https://doi.org/10.3390/math8060961 (read in full on the MDPI page). Same model as 1 with
    absorption `ẋ = Σ u_i - δx`, finite horizon, no discounting; interiority assumed for the
    game. Gives α, δ, ζ, η characteristic functions and their superadditivity and the relation
    `V^δ + V^ζ = V^η + V^α`; it computes no Shapley value.
3.  **E. Gromova, K. Plekhanova, "A differential game of pollution control with participation of
    developed and developing countries"**, Contributions to Game Theory and Management 8 (2015)
    64-83 (read on cyberleninka, OCR with garbled formulas). Two players, absorption, discounting,
    random (exponential) horizon, `u_i ∈ [0, a_i]` with the lower bound binding for player 2 on an
    initial interval; computes the Shapley value on the maxmin, Nash-outsider and
    Petrosyan-Gromova characteristic functions numerically and finds them close but different. No
    closed form and no general statement. Damages differ across players there (heterogeneous
    `β_i`, time-dependent for player 2), so the difference need not come from the bound.
4.  **E. Gromova, A. Tur, P. Barsuk, "A pollution control problem for the aluminum production in
    Eastern Siberia: differential game approach"**, arXiv:2005.08260 (read). Finite horizon,
    absorption, binding lower bound; one hybrid characteristic function only, no comparison.
5.  **G. Zaccour, "Computation of characteristic function values for linear-state differential
    games"**, JOTA 117 (2003) 183-194, https://doi.org/10.1023/A:1023612725533 (abstract only,
    GERAD G-2002-19): "characteristic functions coincide under two different definitions of the
    strategic strength of coalitions" in linear-state games. The abstract does not say which two;
    I expect α and β (maxmin and minmax), as Appendix 2 of item 1 also finds. Not read in full.
6.  **P. V. Reddy, G. Zaccour, "A friendly computable characteristic function"**, Mathematical
    Social Sciences 82 (2016) 18-25, https://doi.org/10.1016/j.mathsocsci.2016.03.008 (abstract
    only): δ characteristic function superadditive with nonempty core for Chander-Tulkens games;
    no Shapley comparison in the abstract.
7.  **L. Petrosjan, G. Zaccour (2003)**, JEDC 27(3) 381-398,
    https://doi.org/10.1016/S0165-1889(01)00053-7, the source: as `claim.md` says, Section 4.2
    discusses the minimax characteristic function and does not use it. I did not reopen the full
    text in this search (paywalled); the Setup is sealed and reviewed.

## Standard argument

The algebraic core is standard: if `w(K) = Σ_{i∈K} Σ_{j∉K} c_ij`, the Shapley value of `w` is
`½ Σ_j (c_ij - c_ji)` (each ordered pair contributes `c_ij` to `i` when `i` precedes `j`, which
happens with probability ½, and `-c_ji` symmetrically). The pairing proof of Proposition 4.4 of
item 1 is this argument for `c_ij` proportional to `d_i d_j`, a symmetric matrix, where the shift
vanishes.

## Conclusion of the search

I found no source that computes the Shapley value on the von Neumann-Morgenstern characteristic
function in the Petrosjan-Zaccour model (absorption, infinite horizon, discounting), nor one that
gives a closed form for the difference of the two Shapley values when a control bound binds. The
strongest baseline is item 1 (equality with interior controls, different model) and the standard
Shapley computation for "pairwise transfer" games. The claim's qualitative content (the two
Shapley values agree in the interior and differ when bounds bind asymmetrically) is new as far as
I could find, but its derivation is short once the per-coalition costs are known.
