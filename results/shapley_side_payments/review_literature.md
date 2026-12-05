# Literature search of the Reviewer

Written after reading only `results/shapley_side_payments/claim.md` and the claim unit
(`domains/pollution_shapley/claims/shapley_side_payments.json`,
`Claims/ShapleySidePayments.lean`), before any other file in `results/shapley_side_payments/`
and before `domains/pollution_shapley/frontier.md`, which I did not open. Run
`20261205T031506Z-reviewer-claude-code-d97b`.

## Question searched

In the model of Petrosjan and Zaccour (2003), [PZ03] (linear damage `π S`, quadratic abatement
cost `γ/2 (e_i - ē_i)²`, absorption `δ`, discount `ρ`, emissions in `[0, ē_i]`, infinite
horizon, characteristic function with Nash outsiders), when an emission bound binds:

*   what is the Shapley value, and how far is it from each player's own cost under cooperation,
    i.e. what side payments does the Shapley allocation require, and who pays whom?
*   when is no side payment needed?
*   can the imputation distribution procedure (IDP) `β_i(t)` of the Shapley value be negative?

Under other names: transfers or side payments of the Shapley value in transboundary pollution
games, asymmetric or heterogeneous players, corner solutions, emission caps binding, "negative
IDP", "nonnegative payments", "irrational-behaviour-proof" conditions, time-consistent payment
schemes, linear-state differential games.

Queries (web search, standard and extended): follow-ups of [PZ03] on side payments and
negative IDP; Shapley value with binding emission bounds or corner solutions; "imputation
distribution procedure" with "negative" in pollution games; Zaccour's tutorial on time
consistency and the Petrosyan-Zaccour handbook chapter; Shapley value vs. own cost without
transfers in symmetric pollution games; Reddy and Zaccour's friendly characteristic function;
heterogeneous emission caps and the direction of transfers.

## What I read, and what it says

1.  **H. Benchekroun and F. Taherkhani, "Adaptation and the Allocation of Pollution Reduction
    Costs", Dynamic Games and Applications 4(1) (2014) 32-57, DOI 10.1007/s13235-013-0085-8.**
    Journal text paywalled (EconPapers record read: authors, title, venue, abstract). I read the
    working paper, CIREQ Cahier 03-2013 (May 2013,
    http://www.cireqmontreal.com/wp-content/uploads/cahiers/03-2013-cah.pdf), text extracted.
    Model: the [PZ03] model with player-specific damage `π_i S` (Section 2). Below (10) it says:
    "We shall focus on interior solutions and therefore assume that" (11), i.e. no emission bound
    binds. It studies how the Shapley value and its IDP react to changes in `π_i` (adaptation);
    Remark 2 notes the game is convex, so the Shapley value is in the core. Proposition 7b notes
    that the derivative of a player's IDP with respect to its damage "can take negative values",
    which is about the sensitivity of the IDP, not its sign. It compares no Shapley value with the
    player's own cooperative cost, computes no side payment, and has no binding bound.
2.  **E. Gromova and K. Plekhanova, "A Differential Game of Pollution Control with
    Participation of Developed and Developing Countries", Contributions to Game Theory and
    Management VIII, 64-83** (gametheory.spbu.ru, text extracted). A two- and three-player
    variant of Masoudi and Zaccour (2013), `u_i ∈ [0, α_i]`, random horizon, open loop. It computes
    the Shapley value on three characteristic functions, including [PZ03]'s, and an IDP. In
    Section 2 it observes that a control "becomes negative" after some `t*` (a bound issue in its
    own model) but it does not compute side payments relative to own cost, and the model is not
    [PZ03]'s.
3.  **S. Liu, H. Gao, L. Wang, M. Zhen, H. Ji, "Time-Consistent Distribution Mechanism in the
    Game of Environmental Management", AMSM 2016 (Atlantis Press)** (text extracted). The [PZ03]
    stock dynamics, Shapley value with a time-consistent IDP (Theorem 1, (15), (17)), interior
    closed forms. No binding bound, no comparison with own cost, no sign of the IDP.
4.  **N. V. Kozlovskaia, "Coalitional Solution in a Game Theoretic Model of Territorial
    Environmental Production"** (gametheory.spbu.ru, first pages read). An extension of [PZ03]
    to Cournot firms with a coalition structure (PMS-vector). Not about side payments of the
    Shapley value or binding bounds.
5.  **Y. Wu, A. Tur, P. Ye, "Sustainable cooperation on the hybrid pollution-control game with
    heterogeneous players", arXiv:2504.12059 (2025)** (HTML, Sections 1 to 5.1 read by a fetch
    agent). Different model (benefit `a_i v_i (b_i - v_i/2)`, periodic absorption, a myopic
    player). It excludes boundary emissions by assumption ("environmentally sustainable"
    strategies, Definition 1). Its allocation is not the Shapley value of [PZ03]'s
    characteristic function; it does not compute side payments relative to own cost.
6.  **P. V. Reddy and G. Zaccour, "A friendly computable characteristic function", Mathematical
    Social Sciences 82 (2016) 18-25** (abstract only, via search results). General games with
    multilateral externalities; not about side payments or the sign of the IDP in [PZ03].
7.  **[PZ03] L. Petrosjan and G. Zaccour, "Time-consistent Shapley value allocation of
    pollution cost reduction", JEDC 27(3) (2003) 381-398, DOI 10.1016/S0165-1889(01)00053-7.**
    Paywalled; I could not read the text. I know it from the claim's description and from how
    the follow-ups above cite it: closed forms under interior emissions, the IDP formula
    `β_i = ρ φ_i - d/dt φ_i`, three-player example.
8.  **M. Luqman et al., "Cost allocation for the problem of pollution reduction: a dynamic
    cooperative game approach", Economic Research 31(1) (2018) 1717-1736.** Found in search
    results (hrcak.srce.hr copy); the claim cites it. I check it in step 3 against what the
    claim says, not here.

Not readable by fetch (bot protection): Cabo and Tidball, "Cooperation in a dynamic setting
with asymmetric environmental valuation and responsibility" (HAL hal-02462071), and a uva.es
preprint (uvadoc 10324/51704) that search results associate with [PZ03] follow-ups. Search
snippets of the first describe asymmetric damage valuation and responsibility for the initial
stock, a different model and question; I do not know the content of the second.

## Baseline that I take

*   For this model, the strongest known results are [PZ03]'s interior closed forms and IDP, and
    Benchekroun-Taherkhani's interior sensitivity analysis. Every follow-up I read keeps the
    interior assumption or uses a different model. I found no source that computes the Shapley
    value of [PZ03] when an emission bound binds, its gap to own cooperative cost, the direction
    of the side payments, or the sign of its IDP.
*   Standard ingredients that the claim's proof sketch uses and that are not new: the Shapley
    value of a "cut" game (`v(K) = Σ_{l∈K, m∉K} c_{lm}`-type) is half the cut weight difference;
    the Shapley value of a game additive over members with size-dependent terms follows by
    counting coalitions by size; the IDP formula `β = ρ φ - φ'` of Petrosjan; that an IDP can be
    negative is a known general concern (I saw it mentioned in search results only, in the
    general time-consistency literature, without reading a paper that states it for this model).
*   Two cases of part 4 are immediate: the symmetric game (equal Shapley values, equal own
    costs, by symmetry) and every `ē_i ≤ a` (nobody emits at Nash or in any coalition, so every
    coalition's cost is `|K| π S/(ρ+δ)` and everyone pays only its own damage). The interior case
    is a corollary of [PZ03]'s closed forms, as the claim says itself.

## Confidence

Medium. [PZ03] itself and the Benchekroun-Taherkhani journal version were not read in full; the
working paper was. The time-consistency literature is large and mostly in Russian-school
proceedings that my fetches could not decode, so a paper treating a negative IDP of the Shapley
value in a [PZ03]-type model with corner solutions may exist without my finding it.
