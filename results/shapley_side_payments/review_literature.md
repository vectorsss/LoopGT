# Literature search of the Reviewer (round of 2026-12-07)

Written before reading anything in `results/shapley_side_payments/` other than `claim.md`, and
before reading `domains/pollution_shapley/frontier.md`.

## Question

The claim computes, in the model of Section 5 of [PZ03] with box constraints `0 ≤ e_i ≤ ē_i` that
may bind, the Shapley value as own cooperative cost plus a constant transfer `τ_i`, says who pays
whom and when `τ = 0`, and finds the sign of the IDP: nonnegative for `n ≤ 4`, negative in some
game for every `n ≥ 5`.

Under other names: "side payments" or "transfers" implied by a cooperative allocation in a
differential game; "self-enforcing" or "no-transfer" agreements; corner or boundary solutions of
the pollution game; nonnegativity of an imputation distribution procedure (IDP), also called a
"payment distribution procedure" or "balanced transfer scheme".

## Searches (web, 2026-12-07)

1.  Petrosjan Zaccour time-consistent Shapley value, corner solution, emission bounds, side
    payments (extended search).
2.  IDP negative payments, Shapley value, differential game, pollution transfers.
3.  Shapley value self-enforcing, no side payments, asymmetric countries, pollution differential
    game; Jørgensen, Martín-Herrán, Zaccour.
4.  "pollution cost reduction" Shapley value with "boundary" or "corner", binding emission
    constraint.
5.  Zaccour, "Time consistency in cooperative differential games: a tutorial", INFOR 46 (2008).
6.  IDP nonnegativity, Petrosyan, irrational-behaviour-proof condition (Yeung 2006; Yeung,
    Petrosyan, Zhuk, Iljina 2010).
7.  Gromova and Plekhanova, a pollution differential game with random horizon and upper critical
    emission values (Contributions to Game Theory and Management 8, 2015).
8.  Kozlovskaya, Petrosyan, Zenkevich, "Coalitional solution of a game-theoretic emission
    reduction model", IGTR 12(3) (2010).

## What was found

*   [PZ03] (JEDC 27(3), 381-398, doi 10.1016/S0165-1889(01)00053-7). This is the source. Its
    closed forms are interior. The search found no follow-up that treats the binding bounds
    `e_i ∈ {0, ē_i}` of its Section 5 model.
*   [LPHBA18] (Econ. Research 31(1), 2018, doi 10.1080/1331677X.2018.1515642, open copy at
    hrcak.srce.hr/file/316734) applies [PZ03] to CO2 data and restates its interior formulas.
*   [BT14] Benchekroun and Taherkhani (DGA 4(1), 2014, doi 10.1007/s13235-013-0085-8), with the
    working paper CIREQ 03-2013. Its title and abstract say it studies the sensitivity of the
    time-consistent Shapley allocation of [PZ03] to adaptation (changes in the damage functions).
    The search results show nothing on binding emission bounds or on transfers relative to own
    cooperative cost.
*   Jørgensen and Zaccour (2001), "Time consistent side payments in a dynamic game of downstream
    pollution", JEDC 25, 1973-1987. Side payments in a different, two-player, upstream and
    downstream model. Not the Shapley value of [PZ03].
*   Gromova and Plekhanova (2015). Two players (developed and developing country), open-loop, a
    random horizon, and an upper critical emission value. The Shapley value under three
    characteristic functions, with an IDP. The snippets do not say whether the bounds bind in its
    analysis or anything about the sign of the IDP. It is a different model (time-dependent
    utility, two players).
*   Kozlovskaya, Petrosyan and Zenkevich (2010), and Petrosyan and Gromova (2014): coalitional
    (two-level) solutions in emission-reduction differential games, with IDPs. Different solution
    concept (a coalition partition, PMS vector).
*   The IDP literature (Petrosyan 1977; Petrosyan and Zenkevich 2009; Yeung 2006; Yeung,
    Petrosyan, Zhuk and Iljina 2010) knows that an IDP can be negative in general, and it studies
    conditions on it, such as the irrational-behaviour-proof condition. The search did not find a
    result on the sign of the IDP in the [PZ03] model.
*   Botteon and Carraro, and the IEA literature on transfers with asymmetric countries (for example
    the CCCEP working paper WP66 on asymmetry and transfers). These are static or coalition-formation
    models, not the Shapley value of [PZ03] in a differential game.

## Standard arguments that might give the claim

*   In [PZ03]'s interior case, value functions are affine in the stock, and the Shapley value of
    the stock term is symmetric across players. The fact that the interior IDP (15) equals each
    player's own cooperative flow cost follows in a few lines from (6) to (15). This part of the
    claim, `τ = 0` under `InteriorEmissions`, is a corollary of the source.
*   The decomposition of the characteristic function into an additive game, with size-dependent
    terms, plus a cut game, and the Shapley value of each, is standard cooperative game theory.
    Here the work is in the explicit form of the coalition values when bounds bind, and in the
    sign analysis of the IDP.

## Strongest baseline found

[PZ03] with its interior closed forms, restated by [LPHBA18] and used by [BT13]/[BT14] under the
interior assumption. The search found no source that computes the Shapley value, the side
payments or the sign of the IDP of this model when an emission bound binds. Confidence is
moderate: the search used search-engine snippets and abstracts, and I read no full text of
Gromova and Plekhanova (2015) or of the journal version [BT14].
