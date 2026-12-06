Written by agents and reviewed by an agent, not by a person.

# Open questions on `affine_congestion`

The sealed Setup is the model of Christodoulou and Koutsoupias, *The price of
anarchy of finite congestion games*, STOC 2005, pp. 67-73,
https://doi.org/10.1145/1060590.1060600 ([CK05]), Section 2: an atomic,
unweighted congestion game with $N \ge 1$ players and finitely many
facilities, in which a pure strategy of a player is a set of facilities,
every player has at least one strategy, and facility $e$ used by $k$ players
has latency $a_{e} k + b_{e}$ with $a_{e}, b_{e} \ge 0$. A player pays the sum
of the latencies of its facilities. The solution concept is the pure Nash
equilibrium, and the two social costs are the sum $\mathrm{Sum}(A)$ and the
maximum $\mathrm{Max}(A)$ of the players' costs. A game is symmetric when all
players have the same strategy set. The pure price of anarchy of a class is
stated through `sumExceeds` and `maxExceeds`: some equilibrium $A$ and some
profile $P$ with cost of $A$ above $r$ times cost of $P$. The calibration
proves the eight theorems of [CK05], Section 3, in this model: for the sum,
$5/2$ for all games with $N \ge 3$ (Theorems 1 and 2) and
$(5N - 2)/(2N + 1)$ for symmetric games (Theorems 3 and 4); for the maximum,
$\Theta(\sqrt{N})$ for all games (Theorems 5 and 6), and an upper bound $5/2$
with a lower bound $(5N + 1)/(2N + 2)$ for symmetric games (Theorems 7 and 8).
Our claim `symmetric_max_cost_exact` (verified, grade `INCREMENTAL`, review
level `agent`) closes the symmetric maximum-cost case: the value is
$(5N + 1)/(2N + 2)$ for $N \ge 3$, $5/3$ for $N = 2$ and $1$ for $N = 1$. The
two-player value of the sum, $2$, is stated without proof in [CK05], proof of
Theorem 2, and attributed to Awerbuch, Azar and Epstein (STOC 2005) and
[CK05] by Fokkema, Hoeksma and Uetz (SAGT 2024, Section 1); it is not listed
below as open.

## Maximum-cost price of anarchy and the size of the strategies

*   **Id.** `max_cost_strategy_size`
*   **Question.** [CK05], Section 1.2, poses it: "An interesting open
    question is how the price of anarchy goes from
    $\Theta(\log N / \log \log N)$ to $\Theta(\sqrt{N})$ as a function of the
    number of facilities in each strategy." For games of the Setup whose
    strategies have at most $s$ facilities, what is the pure price of anarchy
    of the maximum social cost, as a function of $N$ and $s$?
*   **Lower bound.** For $s = 1$ and $f_{e}(k) = k$ (identical users on
    restricted identical links), price of anarchy above
    $\Gamma^{-1}(N) - 2 = \Omega(\log N / \log \log N)$, with $N = m$ users on
    $m$ links: M. Gairing, T. Lücking, M. Mavronicolas and B. Monien, *The
    price of anarchy for restricted parallel links*, Parallel Processing
    Letters 16(1) (2006), 117-131, https://doi.org/10.1142/S0129626406002514,
    Theorem 3.1 (authors' copy read: Sections 1 and 2, Theorem 3.1 with its
    proof, the statement of Theorem 4.2). For $s \ge k$ and
    $N = k^{2} - k + 1$, ratio $k$: [CK05], Theorem 6; in the calibration
    proof only one player has a strategy of more than one facility
    (`Lemmas/MaxLowerBound.lean`). No bound for intermediate $s$ was found.
*   **Upper bound.** $1 + \sqrt{5N/2}$ for every $s$: [CK05], Theorem 5. For
    $s = 1$ and latencies $a_{e} k$ without constant term (identical users on
    restricted related links), price of anarchy below
    $\Gamma^{-1}(N) + 1 = O(\log N / \log \log N)$: Gairing, Lücking,
    Mavronicolas and Monien (2006), Theorem 4.2. For $s = 1$ with
    $b_{e} > 0$, and for intermediate $s$, no bound beyond [CK05], Theorem 5,
    was found.
*   **Our claims.** none
*   **Beyond the Setup.** nothing: the bound on the size of the strategies
    is a condition on `Game.strategies`.

## Symmetric network games on series-parallel networks

*   **Id.** `affine_series_parallel_symmetric`
*   **Question.** For symmetric network congestion games, in which the
    facilities are the edges of a two-terminal series-parallel graph and the
    strategies of every player are its paths from the source to the sink,
    with affine latencies, what is the pure price of anarchy of the sum
    social cost?
*   **Lower bound.** $27/19 - \varepsilon$, with $\varepsilon \to 0$ as
    $N \to \infty$: B. Hao and C. Michini, *The price of anarchy in
    series-parallel network congestion games*, Mathematical Programming 203
    (2024), 499-529, https://doi.org/10.1007/s10107-022-01803-w, Theorem 2
    and its proof (numbering of the preprint of 30 September 2021,
    optimization-online.org, read). It improves $15/11$ of D. Fotakis,
    *Congestion games with linearly independent paths: convergence time and
    price of anarchy*, SAGT 2008, pp. 33-45 (not read), as quoted by Hao and
    Michini.
*   **Upper bound.** $2$, for every $N$: Hao and Michini (2024), Theorem 1.
    Their conclusion says "It remains open whether this gap can be closed or
    further reduced" and conjectures that $2$ is not tight. On general
    networks the symmetric bound $(5N - 2)/(2N + 1)$ of [CK05], Theorem 3, is
    attained by linear network routing games for every $N$: J. Correa, J. de
    Jong, B. de Keijzer and M. Uetz, *The inefficiency of Nash and subgame
    perfect equilibria for network routing*, Mathematics of Operations
    Research 44(4) (2019), 1286-1303,
    https://doi.org/10.1287/moor.2018.0968, Theorem 1 (read). On
    extension-parallel networks the value is $4/3$ (Fotakis, SAGT 2008, not
    read, as quoted by Hao and Michini).
*   **Our claims.** none
*   **Beyond the Setup.** A directed graph whose edges are the facilities,
    the two-terminal series-parallel graphs (by series and parallel
    composition), and the strategy set of its source-to-sink paths. The
    Setup has none of these.

## Sequential price of anarchy with $N$ players

*   **Id.** `sequential_poa_n_players`
*   **Question.** Let the players of a game of the Setup choose their
    strategies one after the other, in a fixed order, each seeing the
    earlier choices, and take the outcomes of subgame perfect equilibria of
    this extensive-form game. What is the worst case, over games with $N$
    players, orders and subgame perfect equilibria, of the ratio of the sum
    social cost of the outcome to the optimum, as a function of $N$? Correa,
    de Jong, de Keijzer and Uetz (2019), Section 6, pose it: "Whether
    instances can be constructed where the sequential price of anarchy is
    asymptotically worse than $\sqrt{n}$ remains open."
*   **Lower bound.** At least $\sqrt{N}/(8\sqrt{6})$ for infinitely many
    $N$, already for symmetric network routing games with linear latencies
    $a_{e} k$: Correa, de Jong, de Keijzer and Uetz (2019), Theorem 5 and the
    remark after its proof (read). For small $N$: exactly $3/2$ for $N = 2$
    and exactly $1039/488$ for $N = 3$: J. de Jong and M. Uetz, *The
    sequential price of anarchy for affine congestion games with few
    players*, Operations Research Letters 47(2) (2019), 133-139,
    https://doi.org/10.1016/j.orl.2019.01.008, Theorems 1 and 8 (preprint
    of 4 February 2019 read; Theorem 8 rests on a computer-solved linear
    program). Above $2.55$ for $N = 4$: K. Kolev, *Sequential price of
    anarchy for atomic congestion games with limited number of players*,
    Master's thesis, University of Twente, 2016 (not read), as quoted by de
    Jong and Uetz, Section 6, and by Correa et al., Section 1.
*   **Upper bound.** $N$, for every $N$: Correa, de Jong, de Keijzer and
    Uetz (2019), Section 6, "trivially upper bounded by the number of
    players", since no facility's latency changes by more than a factor $N$
    between two profiles. For symmetric games with $N = 2$ the value is
    exactly $7/5$: same paper, Theorem 2. No upper bound of order below $N$
    was found.
*   **Our claims.** none
*   **Beyond the Setup.** An order of the players, the extensive-form game
    in which each player's strategy maps the earlier choices to one of its
    sets of facilities, subgame perfect equilibria by backward induction, and
    the outcome profile of a strategy profile. The Setup has only the
    simultaneous game and its pure Nash equilibria.

## Leading constant of the maximum-cost price of anarchy

*   **Id.** `max_cost_sqrt_constant`
*   **Question.** For all games of the Setup with $N$ players, the pure price
    of anarchy of the maximum social cost is $\Theta(\sqrt{N})$. What is its
    exact value as a function of $N$, or at least the constant $c$ with price
    of anarchy $(c + o(1)) \sqrt{N}$?
*   **Lower bound.** For $N = k^{2} - k + 1$ players, $k \ge 2$, a game with
    ratio exactly $k$, that is $(1 + \sqrt{4N - 3})/2$, so $c \ge 1$: [CK05],
    Theorem 6 and its proof (calibration target `maxLowerBound`). No other
    construction was found.
*   **Upper bound.** $\mathrm{Max}(A) \le (1 + \sqrt{5N/2}) \mathrm{Max}(P)$
    for every pure Nash equilibrium $A$ and profile $P$, so
    $c \le \sqrt{5/2}$: [CK05], Theorem 5 and the last line of its proof
    (Theorem 4 of the authors' version,
    https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf; calibration target
    `maxUpperBound`). Both versions print the square root on that line (the
    revision of the challenge checked the page image of the proceedings);
    text extraction drops it, so the "slip" that `findings.md` records is a
    misreading.
*   **Our claims.** none
*   **Beyond the Setup.** nothing

## Symmetric graphic matroid games with $N \ge 5$ players

*   **Id.** `graphic_matroid_symmetric_n_players`
*   **Question.** For symmetric games in which the facilities are the edges
    of a graph and the strategies of every player are its spanning trees,
    with exactly $N$ players and affine latencies, is the pure price of
    anarchy of the sum social cost equal to $(5N - 2)/(2N + 1)$, the value
    for all symmetric games, for every $N \ge 5$? The same question is open
    for symmetric matroid congestion games in general (Hao and Michini, TEAC
    2026, Section 6).
*   **Lower bound.** $5N/(2N + 3)$ for every $N$, from the instances of
    W. Fokkema, R. Hoeksma and M. Uetz, *Price of anarchy for graphic matroid
    congestion games*, SAGT 2024, LNCS 15156, pp. 371-388,
    https://doi.org/10.1007/978-3-031-71033-9_21, proof of Theorem 6 (cost
    ratio $10N^{2}/(4N^{2} + 6N)$; the paper lists $1.923$, $2$, $2.058$ and
    $2.105$ for $N = 5, 6, 7, 8$). The value $(5N - 2)/(2N + 1)$ is reached
    in the limit for $N = 2$ (Theorem 3), $N = 3$ and $N = 4$ (Theorem 5),
    and $5/2$ as $N \to \infty$ (Theorem 6), with linear costs, which the
    Setup contains ($b_{e} = 0$). Their Theorem 4 states that no finite graph
    attains $(5N - 2)/(2N + 1)$ exactly. Their Section 5 names the
    constructions for each finite $N \ge 5$ as the remaining problem. Read in
    full.
*   **Upper bound.** $(5N - 2)/(2N + 1)$: [CK05], Theorem 3, which holds for
    all symmetric games (calibration target `symmetricSumUpperBound`).
*   **Our claims.** none
*   **Beyond the Setup.** A graph on the facilities and the set of its
    spanning trees (a multigraph if parallel edges are needed, as in the
    constructions of Fokkema, Hoeksma and Uetz).

## Symmetric paving matroid games

*   **Id.** `paving_matroid_symmetric`
*   **Question.** For symmetric games in which the strategies of every
    player are the bases of a paving matroid on the facilities (a matroid
    whose circuits all have at least as many elements as its rank), with
    affine latencies, what is the worst-case pure price of anarchy of the
    sum social cost?
*   **Lower bound.** $13/9$: B. Hao and C. Michini, *Price of anarchy in
    paving matroid congestion games*, ACM Transactions on Economics and
    Computation 14 (2026), https://doi.org/10.1145/3787968, Theorem 1.1, by
    an instance with $N = 6$ players; conference version SAGT 2024, LNCS
    15156, pp. 353-370, https://doi.org/10.1007/978-3-031-71033-9_20. Read in
    full in the manuscript submitted to the journal (optimization-online.org);
    the numbering may differ in the published version.
*   **Upper bound.** $17/7$: Hao and Michini (2026), Theorem 1.3. They
    conjecture that it is not tight (Remark 2 and Section 6).
*   **Our claims.** none
*   **Beyond the Setup.** Matroids on the facilities, their bases, and
    paving matroids. Mathlib has `Matroid`; the Setup does not use it.

## Symmetric $k$-uniform games

*   **Id.** `k_uniform_symmetric`
*   **Question.** For symmetric games in which the strategies of every
    player are all sets of exactly $k$ facilities, with affine latencies,
    what is the pure price of anarchy of the sum social cost, as a function
    of $N$ and $k$, and its supremum over all $N$? De Jong, Kern,
    Steenhuisen and Uetz (2018), Section 7, pose the first part: "the most
    natural open problem is to find out whether the price of anarchy equals
    $\approx 1.35188$ also for instances with only a few players."
*   **Lower bound.** About $1.35188$, approached as $N, k \to \infty$:
    J. de Jong, W. Kern, B. Steenhuisen and M. Uetz, *The asymptotic price of
    anarchy for k-uniform congestion games*, WAOA 2017, LNCS 10787 (2018),
    pp. 317-328, https://doi.org/10.1007/978-3-319-89441-6_23, Section 6
    (authors' final version read). The same paper proves that every sequence
    of instances with $N \to \infty$ has limit superior below $1.35189$
    (Theorem 1). For $k = 1$ the value is $4/3$ (Lücking, Mavronicolas,
    Monien and Rode, TCS 2008; Fotakis; not read, as quoted by Fokkema,
    Hoeksma and Uetz, SAGT 2024, Section 1).
*   **Upper bound.** Below $1.4131$ for every $N$: de Jong, Kern, Steenhuisen
    and Uetz (2018), abstract and Section 7, as a sketch, not a numbered
    theorem. The best numbered theorem is $28/13$: J. de Jong, M. Klimm and
    M. Uetz, *Efficiency of equilibria in uniform matroid congestion games*,
    SAGT 2016, LNCS 9928, pp. 105-116,
    https://doi.org/10.1007/978-3-662-53354-3_9, Theorem 1 (not read in this
    survey; read by the review of the challenge, recorded in
    `challenges/k_uniform_symmetric_review_agent.md`).
*   **Our claims.** none
*   **Beyond the Setup.** nothing: the strategy set of all $k$-sets of
    facilities is `Finset.powersetCard k Finset.univ`.

## Maximum-cost price of anarchy on series-parallel networks

*   **Id.** `max_cost_series_parallel_symmetric`
*   **Question.** For the symmetric network games of
    `affine_series_parallel_symmetric` (paths of a two-terminal
    series-parallel graph, affine latencies), what is the pure price of
    anarchy of the maximum social cost, as a function of $N$ and in the
    limit $N \to \infty$?
*   **Lower bound.** $27/19 - \varepsilon$, with $\varepsilon \to 0$ as
    $N \to \infty$: B. Hao and C. Michini, *Inefficiency of pure Nash
    equilibria in series-parallel network congestion games*, preprint,
    optimization-online.org, November 2021 (read), Theorem 4: on every class
    of networks closed under series composition, the worst case of the
    maximum cost is at least that of the sum, with the same $N$; combined
    with Hao and Michini (2024), Theorem 2. The journal version is B. Hao and
    C. Michini, *Inefficiency of pure Nash equilibria in network congestion
    games: the impact of symmetry and network structure*, ACM Transactions
    on Economics and Computation 12(3) (2024), 1-30,
    https://doi.org/10.1145/3665590 (not read; the Crossref abstract keeps
    the maximum-cost results; the numbering may differ).
*   **Upper bound.** $5/2$ for every $N$: [CK05], Theorem 7, which holds for
    all symmetric games. The bound $y(D) z(D)$ of Hao and
    Michini (preprint 2021), Theorem 3, is $6$ for affine latencies by their
    definitions (1) and (3), so weaker. No bound specific to series-parallel
    networks below the general symmetric one was found.
*   **Our claims.** `symmetric_max_cost_exact` (verified, `INCREMENTAL`,
    review level `agent`) lowers the upper bound for all symmetric games,
    and so for this class, from $5/2$ to $(5N + 1)/(2N + 2)$ for every $N$
    ($5/3$ for $N = 2$, $1$ for $N = 1$).
*   **Beyond the Setup.** The same as `affine_series_parallel_symmetric`: a
    directed graph on the facilities, two-terminal series-parallel graphs
    and the strategy set of source-to-sink paths.

## Proposals

*   none: the one claim developed on this domain, `symmetric_max_cost_exact`,
    needed no definition that the Setup lacks. The parts "Beyond the Setup"
    above name the definitions that a claim on each question would need; the
    series-parallel networks are shared by two questions, and the sequential
    game would need a model of extensive-form play that the Setup does not
    have.
