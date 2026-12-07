# Literature search of the Reviewer (run 20261207T073706Z-reviewer-claude-code-1795)

Written after reading only `claim.md`, the claim unit's JSON and its statement file
`Claims/ShapleySidePayments.lean`, and before reading anything else in `results/shapley_side_payments/`
or `domains/pollution_shapley/frontier.md`.

## Question searched

In the game of [PZ03] (Petrosjan and Zaccour, JEDC 27 (2003) 381-398), with emission bounds
`e_i ∈ [0, ē_i]` that may bind: does any source (a) compute the Shapley value on the
characteristic function built on the feedback Nash equilibrium when some bound binds, (b) compare
it with each player's own cooperative cost, i.e. compute the side payments, (c) characterise when
no side payment is needed, or (d) study the sign of the IDP (4) of [PZ03]?

## Searches (web search, standard and extended)

1.  "Petrosjan Zaccour time-consistent Shapley value pollution cost reduction emission bounds
    binding corner solution".
2.  "imputation distribution procedure negative payment Shapley value pollution differential game".
3.  "Shapley value side payments transboundary pollution differential game asymmetric capacities
    transfers own cooperative cost".
4.  "sensitivity analysis Shapley allocation pollution damage parameters ... Petrosjan Zaccour model".
5.  Extended: "Petrosjan Zaccour Shapley value emission constraint ē nonnegative emissions upper
    bound cooperative differential game linear state".
6.  "A Cooperative Pollution Control Differential Game with Randomly Switching Payoffs" emission
    constraint Shapley.
7.  "Shapley value IDP negative pollution cost reduction asymmetric countries imputation
    distribution procedure sign nonnegative condition".
8.  "Yeung's condition coalitional solution game of pollution cost reduction".
9.  "Jørgensen Martín-Herrán Zaccour agreeability time consistency linear-state differential games".

## What I found and read

*   **[PZ03]** itself: bibliographic records only in this search (EconPapers, SPbU portal). The
    model is known to me from the claim; the claim reports that its closed forms come from
    first-order conditions (interior case). I did not re-read the paper text in this run.
*   **Benchekroun and Taherkhani**, *Adaptation and the Allocation of Pollution Reduction Costs*,
    Dynamic Games and Applications 4(1) (2014) 32-57 (EconPapers record
    RePEc:spr:dyngam:v:4:y:2014:i:1:p:32-57; working paper CIREQ 03-2013). Search snippets only:
    it uses the time-consistent Shapley allocation of [PZ03] and studies how it changes with
    damage parameters; "the Shapley value approach ... does not necessarily provide the right
    incentives". Nothing in the snippets on binding bounds, side payments or the sign of the IDP.
    The closest follow-up found.
*   **Luqman, Peng, Huang, Bibi, Ahmad** (2018), Economic Research-Ekonomska Istraživanja
    31(1) 1717-1736, doi 10.1080/1331677X.2018.1515642: applies [PZ03] to CO2 and uses its IDP.
    Snippets only: no binding bound, transfer or IDP sign mentioned.
*   **Iljina and Kozlovskaya**, *D. W. K. Yeung's condition for the coalitional solution of the
    game of pollution cost reduction*, Contributions to Game Theory and Management 3 (2010)
    171-181 (mathnet cgtm84; read through a subagent from an OCR copy on cyberleninka). The
    dynamics of [PZ03] with `0 ≤ u_i ≤ ū_i` stated once; the Nash strategy comes from an
    unconstrained first-order condition, so the solution is implicitly interior. It studies a
    PMS-vector (coalitional Shapley) and its distribution procedure and proves Yeung's
    irrational-behaviour-proof condition. No side payments relative to own cooperative cost, no
    discussion of the sign of the distribution procedure, no corners.
*   **Jørgensen, Martín-Herrán and Zaccour**, *Agreeability and time consistency in linear-state
    differential games*, JOTA 119 (2003) 49-63, doi 10.1023/B:JOTA.0000005040.78280.a6 (GERAD
    G-2002-54). Abstract only (paywalled): conditions for agreeability and time consistency in
    linear-state games with an environmental example. It might contain the general observation
    that in linear-state games the allocation/payment schedule is affine in the state; I could not
    check whether it treats bounds or payment signs. Low relevance to parts 1-4, some relevance to
    the framing of part 5 (individual rationality over time, not sign of the IDP).
*   **Grabisch, Parilina, Rusinowska, Zaccour**, *Formation of international environmental
    agreements and payoff allocation*, arXiv:2610.35443 (Oct 2026). Read the abstract and the first
    part of the HTML through a subagent: static model `B_i(e_i) - D_i(Σe)`, interior solution,
    Markovian process value; not this model, no IDP. Not relevant.
*   **A Cooperative Pollution Control Differential Game with Randomly Switching Payoffs**, Games
    (MDPI) 17(3) 28, doi 10.3390/g17030028: a search snippet says it builds the characteristic
    function "where k_i > 0 is the emission constraint of player i". MDPI refused the fetch (403),
    so I could not read it, nor confirm its authors. It is a stochastic switching extension; it
    could compute characteristic functions with emission caps. Whether it treats binding caps or
    the sign of an IDP is unknown to me.
*   Further hits (Tijuana watershed Shapley vs. NAFTA transfers; Cabo and Tidball on asymmetric
    regions; Xiao et al. 2022 assistant investments; Kolabutin 2014 two-level cooperation; Entropy
    2023 switched pollution control) are different models, none with the side payments of the
    Shapley value of [PZ03] at binding bounds.

## Standard arguments that could give the claim

*   The Shapley value of a game `v(K) = Σ_{l∈K} f(x_l, |K|) + (cut part)` is computed by counting
    coalitions by size; the cut part `|K| Σ_{l∉K} p_l` has Shapley value `(Σ p_l - n p_i)/2`
    (cut games / graph games, standard). So the formula for `τ` is a mechanical (if lengthy)
    Shapley computation once the coalition values at corners are known. The coalition values at
    corners are themselves an elementary projection `max(0, ē_l - |K| a)` of the interior
    optimum, because the problem is separable and the stock is linear.
*   That the IDP of a linear-state game is the instantaneous cost plus `ρ` times a constant
    whenever the allocation differs from own cost by a constant is immediate from (4).
*   Symmetric-game and interior-case "no transfers" are short corollaries of [PZ03]'s closed forms.

## Strongest baseline found

[PZ03] (interior case, closed forms (6)-(15)) and its follow-ups [BT13/BT14], Luqman et al. 2018 and
Iljina-Kozlovskaya 2010, all interior. No source found computes the Shapley value, the side
payments or the sign of the IDP of this model when a bound binds. The unread Games 17(3) 28 paper
and the JOTA paper are the residual risk.
