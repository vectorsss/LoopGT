# Independent literature search (Reviewer, round 2)

Written before reading anything in `results/price_of_anarchy/` other than `claim.md`, and
before reading `domains/pollution_shapley/frontier.md`. It replaces the file of the earlier
round, which I did not read before writing this one.

## Question searched

The price of anarchy (total cost at a Nash equilibrium over the minimal total cost) of the
pollution game of Petrosjan and Zaccour (2003), Section 5: `n` players, linear stock dynamics,
quadratic emission cost `γ/2 (e_i - ē_i)²`, linear damage `π S`, box `0 ≤ e_i ≤ ē_i`; and, by
the mathematical statement rather than the application's words, the price of anarchy of an
`n`-player public-bad game with quadratic private cost, linear damage and box constraints.

## Searches (web, December 2026)

1.  "price of anarchy transboundary pollution differential game emission bound linear state".
2.  "Petrosjan Zaccour 2003 pollution cost reduction Shapley value price of anarchy ratio
    noncooperative cooperative cost".
3.  "\"price of anarchy\" \"pollution\" differential game n players \"2n-1\" OR
    \"n^2/(2n-1)\"".
4.  "price of anarchy public goods game quadratic cost linear benefit tight bound n players
    nonnegativity constraint".
5.  "Parilina Sedakov Zaccour \"Price of anarchy in a linear-state stochastic dynamic game\"
    pollution emission bounds".
6.  "efficiency loss noncooperative pollution game ratio Nash cost to cooperative cost bound
    \"price of anarchy\" emissions abatement climate".
7.  "price of anarchy linear-quadratic games box constraints tight bound \"n^2/(2n-1)\"".
8.  "Başar Zhu prices of anarchy information cooperation differential games N/sqrt(2N-1)
    feedback".

## What I found and read

*   **[PZ03]** L. Petrosjan, G. Zaccour, *Time-consistent Shapley value allocation of pollution
    cost reduction*, J. Econ. Dyn. Control 27(3) (2003) 381-398,
    doi:10.1016/S0165-1889(01)00053-7. Bibliographic record read on EconPapers (authors, title,
    journal, volume, issue, pages, year; the download link is ScienceDirect pii
    S0165-1889(01)00053-7, matching the DOI). The full text is paywalled; I did not read it. I
    rely on the sealed Setup for its model. No follow-up surfaced by searches 1, 2 and 6
    computes a ratio of its noncooperative to its cooperative cost.
*   **[PSZ17]** E. Parilina, A. Sedakov, G. Zaccour, *Price of anarchy in a linear-state
    stochastic dynamic game*, EJOR 258(2) (2017) 790-800, doi:10.1016/j.ejor.2016.09.025.
    Read: the IDEAS record and abstract, and the GERAD page of the working paper G-2016-15
    (March 2016, title *Price of anarchy in a dynamic game of environmental management*, same
    authors), whose abstract says the PoA of a linear-state game on an event tree is derived
    analytically with lower and upper bounds, and studied in an environmental model with and
    without economic interaction. The IDEAS abstract defines the PoA as the ratio of a
    player's cooperative to noncooperative outcome. Full text paywalled, no PDF on the GERAD
    page. This is the closest work: a co-author of [PZ03], a linear-state pollution game, the
    price of anarchy. Whether it has emission bounds that bind, or a closed form in `n`, I
    cannot tell.
*   **[BZ11]** T. Başar, Q. Zhu, *Prices of anarchy, information, and cooperation in
    differential games*, Dyn. Games Appl. 1(1) (2011) 50-73, doi:10.1007/s13235-010-0002-3,
    arXiv:1103.2579. I read the arXiv abstract page and, in text extracted from the arXiv PDF
    (v1, scratch copy in the run directory), the abstract, the opening of Section 1 and
    Section 6.2 with Table 1; Sections 1 to 3.1 through a fetch agent.
    Definition 2 is the worst-case ratio over Nash equilibria of the total game cost to the
    optimal social cost. Its models are scalar LQ games, `ẋ = a x + Σ b_i u_i` with cost
    `∫ (q_i x² + r_i u_i²) dt` (Section 3.1), quadratic in the state, no control bounds; its
    Section 6 example is flow control, and Table 1 (Section 6.2) gives the feedback PoA
    `N/√(2N-1)` for the normalised flow-control game. The text has no pollution or emission
    model and no game whose cost is linear in the state. The arXiv abs page shows no journal
    reference; the journal data come from search results (IDEAS, dblp, Springer link). Not a
    baseline for this model: a different game, and its ratio is not `n²/(2n-1)`.
*   Neighbouring work surfaced but not about this ratio: Calle-Martín's thesis on transboundary
    pollution games; arXiv:1912.00481 (spatial transboundary pollution, linear-state); the
    mean-field carbon regulation paper arXiv:2102.09434 (a PoA for producers under a tax, a
    different model); Benchekroun and Taherkhani (2014, DGA 4(1)) on adaptation in the [PZ03]
    framework (abstract only: about the Shapley allocation, not efficiency loss); Zhu and
    Başar's ACC 2010 paper on PoA in `N`-person LQ differential games (not read). None of these
    gives a price of anarchy of [PZ03]'s model.
*   No search returned `n²/(2n-1)` or `(2n²-2n+1)/n²` as a price of anarchy in any model.

## My own view of the baseline

*   No published value of this price of anarchy found. The strongest baseline is the closed
    forms of [PZ03] under the interior condition, from which the interior ratio `q_n` follows by
    arithmetic (rubric item 6: a quantity computed from closed forms that the source prints,
    over a region the Setup assumes, is a corollary).
*   Standard arguments that bear on the novelty grade: in a linear-state game with damage linear
    in the stock, the feedback equilibrium and the cooperative optimum are constant in the
    state (Dockner, Jørgensen, Long and Sorger, *Differential Games in Economics and Management
    Science*, 2000, linear-state games; a textbook fact, not read here), and both totals
    separate into a stock term common to both plus one static term per player. The price of
    anarchy is then that of a static `n`-player public-bad game with quadratic private cost
    and box constraints: a one-variable maximisation. I independently redid this computation
    (scratch `poa_check.py` in the run directory) and get exactly `r_n = n²/(2n-1)` at
    `ē_i/a = 2 - 1/n` and `q_n = (2n²-2n+1)/n²` at `ē_i/a = n`, and a random search over
    heterogeneous games with positive stock never exceeds `r_n`.
*   That the inefficiency of an `n`-player commons with linear damage grows linearly in `n` is
    textbook knowledge; the exact constant with binding bounds is not something I found.
