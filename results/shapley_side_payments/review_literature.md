# Literature search of the Reviewer, round 2

Written before reading `evidence.md`, `response.md`, the proof, the earlier review, and
`domains/pollution_shapley/frontier.md`. Read so far: `claim.md`, the claim unit
(`domains/pollution_shapley/claims/shapley_side_payments.json`,
`Claims/ShapleySidePayments.lean`).

## Question

In the model of [PZ03] (cost `γ/2 (e_i - ē_i)² + π S`, `e_i ∈ [0, ē_i]`, linear stock dynamics
with decay, infinite horizon, characteristic function with outsiders at the Nash equilibrium):
(i) the Shapley value and its IDP when some emission bound binds in some coalition's optimum;
(ii) the Shapley value minus each player's own cooperative cost (the side payments), and when they
vanish; (iii) the sign of the IDP.

## Searches

Web searches (2026-12-05) on: Petrosjan-Zaccour with binding emission constraints and corner
solutions; IDP with negative payments in pollution games; Shapley value of differential pollution
games with heterogeneous players and asymmetric emission bounds; Gromova-Plekhanova emission upper
bounds; control and state constraints with a time-consistent Shapley value; Benchekroun-Taherkhani;
the irrational-behaviour-proof condition; the Petrosyan-Zaccour Handbook chapter; n non-identical
players with emission upper bounds.

## What I read and what it says

*   **[PZ03]** Petrosjan and Zaccour, JEDC 27(3) (2003) 381-398,
    doi:10.1016/S0165-1889(01)00053-7. Full text not available to me (Elsevier; the GERAD
    working paper G-99-22, March 1999, has a landing page with the abstract but no PDF link that I
    could reach). I rely on its restatement in [LPHBA18] and on the abstract: "We compute the
    characteristic function for all possible coalitions and apply the Shapley value to determine a
    fair distribution of the total cooperative cost among players."
*   **[LPHBA18]** Luqman, Peng, Huang, Bibi, Ahmad, Economic Research-Ekonomska Istraživanja
    31(1) (2018) 1717-1736, doi:10.1080/1331677X.2018.1515642, open copy
    https://hrcak.srce.hr/file/316734 (read, Sections 2 to 4 by text extraction). It restates the
    model of [PZ03] (its (1)-(7): `C_i(z_i) = c/2 (z_i - z̄_i)²`, `0 ≤ z_i ≤ z̄_i`, `D_i = p_i y`,
    the outsiders of a coalition at the Nash equilibrium) and the closed forms, with the IDP (35)
    `λ_i(t) = p y^I(t) + n² p² / (2c(ρ+δ)²)`, which is the interior formula. It does not discuss
    a binding bound, a side payment relative to own cooperative cost, or the sign of the IDP.
*   **[BT14]** Benchekroun and Taherkhani, *Adaptation and the Allocation of Pollution Reduction
    Costs*, Dynamic Games and Applications 4(1) (2014) 32-57, doi:10.1007/s13235-013-0085-8.
    Journal text not read (subscription). Working paper CIREQ Cahier 03-2013 (May 2013,
    http://www.cireqmontreal.com/wp-content/uploads/cahiers/03-2013-cah.pdf) read by text
    extraction. It is the model of [PZ03] with player-specific damages `π_i`, and it states
    "We shall focus on interior solutions and therefore assume that" (its (11)) a condition under
    which every emission is interior. Its questions are the comparative statics of the Shapley
    value in the damages (adaptation); it remarks that a derivative of the IDP "can take negative
    values", not the IDP itself. Transfers appear only in its literature review. Binding bounds:
    not treated.
*   **Gromova and Plekhanova**, *A Differential Game of Pollution Control with Participation of
    Developed and Developing Countries*, Contributions to Game Theory and Management VIII (2015)
    64-83 (CyberLeninka page read via a fetch agent). Different model (Masoudi-Zaccour 2013:
    revenue `a_i u_i - u_i²/2`, random horizon). It notes that a control can reach the boundary of
    its admissible set after some instant, computes the Shapley value for three characteristic
    functions and an IDP, but does not compare the Shapley value with own cooperative payoffs and
    does not discuss the sign of the IDP. Not a baseline for this claim.
*   **Gromova, Marova, Gromov**, arXiv:1907.07528 (η-characteristic function). Finite horizon,
    revenue `b_i u_i - u_i²/2`, `u_i ∈ [0, b_i]`, with a regularity assumption that keeps controls
    interior (per the fetch agent's summary). Different model; no side payments, no IDP sign.
*   **Grabisch, Parilina, Rusinowska, Zaccour**, arXiv:2610.35443 (2026). Static IEA model with
    the γ-characteristic function and a process value; no stock, no IDP. Not relevant.
*   **Yeung (2006) / Yeung, Petrosyan, Zhuk, Iljina (2010)**, the irrational-behaviour-proof
    condition: a known concern in the literature that IDP payments along the path need not keep
    each player above its noncooperative cost. Only abstracts and snippets seen. That an IDP can
    be negative is a generic possibility; I found no statement of it for this model.
*   **Petrosyan and Zaccour**, *Cooperative Differential Games with Transferable Payoffs*,
    Handbook of Dynamic Game Theory (2018), doi:10.1007/978-3-319-44374-4_12. Not read; snippets
    show it surveys time consistency, IDPs and the Shapley value. Could contain a remark on the
    interior case of [PZ03] (that the IDP equals own cooperative cost); unlikely to treat binding
    bounds.

## Baseline that I take

*   Interior case (`InteriorEmissions`): [PZ03]'s closed forms, as restated in [LPHBA18] (35),
    give an IDP equal to each player's instantaneous cooperative cost, `π S^I + γ/2 (n a)²`. So
    "no side payment in the interior case" is an immediate reading of [PZ03], whether or not
    [PZ03] remarks on it.
*   Binding bounds: no source found computes the Shapley value, the IDP or the side payments of
    this model when a bound binds. The closest follow-ups ([BT14], [LPHBA18]) assume interior
    emissions.
*   Negative IDP: known to be possible in general (motivation of the irrational-behaviour-proof
    literature); no source found gives it for this model, nor a threshold in `n`.

The novelty of parts 1 to 3 and 5, and of the non-interior cases of part 4, therefore stands on my
search, with the caveats that [PZ03] itself, the journal version of [BT14] and the Handbook chapter
were not read in full.

## Addendum, after step 3

`notes/sources/pz2003.pdf`, which a human left, is the published text of [PZ03] (title page with
PII `S0165-1889(01)00053-7`). I read it after the search above, by text extraction: the
introduction (page 383, "how to design transfer mechanisms so that each player would be better
off under cooperation (after transfer) than by acting alone"), Section 5 (the model, with
`0 ≤ e_i ≤ ē_i`) and Section 5.6 ((15), the IDP `π S^I(t) + 9π²/(2γ(ρ+δ)²)` for three players).
A search of the whole extracted text finds no mention of interior or corner solutions, of a
binding bound, of side payments relative to a player's own cost, or of the sign of the IDP. This
confirms the baseline above; the search itself is unchanged.
