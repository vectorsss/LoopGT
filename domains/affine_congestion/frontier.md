Written by agents, not reviewed.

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
The two-player value of the sum, $2$, is stated without proof in [CK05], proof
of Theorem 2, and attributed to Awerbuch, Azar and Epstein (STOC 2005) and
[CK05] by Fokkema, Hoeksma and Uetz (SAGT 2024, Section 1); it is not listed
below as open.

## Leading constant of the maximum-cost price of anarchy

*   **Id.** `max_cost_sqrt_constant`
*   **Question.** For all games of the Setup with $N$ players, the pure price
    of anarchy of the maximum social cost is $\Theta(\sqrt{N})$. What is its
    exact value as a function of $N$, or at least the constant $c$ with price
    of anarchy $(c + o(1)) \sqrt{N}$?
*   **Lower bound.** For $N = k^{2} - k + 1$ players, $k \ge 2$, a game with
    ratio exactly $k$, that is $(1 + \sqrt{4N - 3})/2$, so $c \ge 1$: [CK05],
    Theorem 6 and its proof (calibration target `maxLowerBound`). For other
    $N$ no construction beyond this one was found.
*   **Upper bound.** $\mathrm{Max}(A) \le (1 + \sqrt{5N/2}) \mathrm{Max}(P)$
    for every pure Nash equilibrium $A$ and profile $P$, so
    $c \le \sqrt{5/2}$: [CK05], Theorem 5 and the second-to-last line of its
    proof; the printed last line reads $(1 + 5/2 N)$, a typographic slip
    recorded in `findings.md` (calibration target `maxUpperBound`).
*   **Our claims.** none
*   **Beyond the Setup.** nothing

## Maximum-cost price of anarchy of symmetric games with $N$ players

*   **Id.** `max_cost_symmetric_n_players`
*   **Question.** For symmetric games of the Setup with exactly $N$ players,
    what is the pure price of anarchy of the maximum social cost, as a
    function of $N$?
*   **Lower bound.** $(5N + 1)/(2N + 2)$ for every $N \ge 3$: [CK05],
    Theorem 8 and its proof; the construction needs $N \ge 3$
    (`findings.md`; calibration target `symmetricMaxLowerBound`). For
    $N = 2$ none known: [CK05] gives no construction, and the searches below
    found none.
*   **Upper bound.** $5/2$ for every $N$: [CK05], Theorem 7 (calibration
    target `symmetricMaxUpperBound`). The two bounds meet only as
    $N \to \infty$. Searches for a follow-up (by the bound
    $(5N + 1)/(2N + 2)$, and by "symmetric congestion games, maximum social
    cost, linear latencies") found no other bound.
*   **Our claims.** none
*   **Beyond the Setup.** nothing

## Maximum-cost price of anarchy and the size of the strategies

*   **Id.** `max_cost_strategy_size`
*   **Question.** [CK05], Section 1.2, poses it: "An interesting open
    question is how the price of anarchy goes from
    $\Theta(\log N / \log \log N)$ to $\Theta(\sqrt{N})$ as a function of the
    number of facilities in each strategy." For games of the Setup whose
    strategies have at most $s$ facilities, what is the pure price of anarchy
    of the maximum social cost, as a function of $N$ and $s$?
*   **Lower bound.** For $s = 1$, $\Omega(\log N / \log \log N)$: M. Gairing,
    T. Lücking, M. Mavronicolas and B. Monien, *Computing Nash equilibria for
    scheduling on restricted parallel links*, STOC 2004, pp. 613-622 (not
    read), as quoted by [CK05], Section 1.2. Whether that result is stated
    for $f_{e}(k) = k$ only or for affine latencies has not been checked. For
    $s \ge k$ and $N = k^{2} - k + 1$, ratio $k$: [CK05], Theorem 6; in the
    calibration proof only one player has a strategy of more than one
    facility (`Lemmas/MaxLowerBound.lean`). No bound for intermediate $s$ was
    found.
*   **Upper bound.** $1 + \sqrt{5N/2}$ for every $s$: [CK05], Theorem 5. For
    $s = 1$, $O(\log N / \log \log N)$: Gairing, Lücking, Mavronicolas and
    Monien, STOC 2004 (not read), as quoted by [CK05], Section 1.2, with the
    same caveat on the latencies. No bound for intermediate $s$ was found.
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
    and Section 5 (numbering of the preprint of 30 September 2021, read in
    full). It improves $15/11$ of D. Fotakis, *Congestion games with linearly
    independent paths: convergence time and price of anarchy*, SAGT 2008,
    pp. 33-45 (not read), as quoted by Hao and Michini.
*   **Upper bound.** $2$, for every $N$: Hao and Michini (2024), Theorem 1
    and Section 3. They conjecture that $2$ is not tight (Section 6). On
    general networks the symmetric bound $(5N - 2)/(2N + 1)$ of [CK05],
    Theorem 3, is attained: J. Correa, J. de Jong, B. de Keijzer and
    M. Uetz, *The inefficiency of Nash and subgame perfect equilibria for
    network routing*, Mathematics of Operations Research 44(4) (2019),
    1286-1303, https://doi.org/10.1287/moor.2018.0968 (not read), as quoted
    by Hao and Michini (2024), Section 1. On extension-parallel networks the
    value is $4/3$ (Fotakis, SAGT 2008, not read, as quoted by Hao and
    Michini).
*   **Our claims.** none
*   **Beyond the Setup.** A directed graph whose edges are the facilities,
    the two-terminal series-parallel graphs (by series and parallel
    composition), and the strategy set of its source-to-sink paths. The
    Setup has none of these.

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
    Computation 14 (2026), https://doi.org/10.1145/3787968, Theorem 1.1;
    conference version SAGT 2024, LNCS 15156, pp. 353-370,
    https://doi.org/10.1007/978-3-031-71033-9_20. Read in full in the
    manuscript submitted to the journal (optimization-online.org); the
    numbering may differ in the published version.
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
    of $N$ and $k$, and its supremum over all $N$?
*   **Lower bound.** Above $4/3$: J. de Jong, M. Klimm and M. Uetz,
    *Efficiency of equilibria in uniform matroid congestion games*, SAGT
    2016, LNCS 9928, pp. 105-116,
    https://doi.org/10.1007/978-3-662-53354-3_9 (not read), as quoted by
    Fokkema, Hoeksma and Uetz (SAGT 2024), Section 1. About $1.35188$ as
    $N \to \infty$: J. de Jong, W. Kern, B. Steenhuisen and M. Uetz, *The
    asymptotic price of anarchy for k-uniform congestion games*, WAOA 2017,
    LNCS 10787 (2018), pp. 317-328,
    https://doi.org/10.1007/978-3-319-89441-6_23 (not read), as quoted by
    Hao and Michini (TEAC 2026), Section 1. For $k = 1$ the value is $4/3$
    (Lücking, Mavronicolas, Monien and Rode, TCS 2008; Fotakis; not read, as
    quoted by Fokkema, Hoeksma and Uetz).
*   **Upper bound.** About $1.4131$ for every $N$: de Jong, Kern,
    Steenhuisen and Uetz (WAOA 2017, not read), as quoted by Hao and Michini
    (TEAC 2026), Section 1, and by Fokkema, Hoeksma and Uetz (SAGT 2024),
    Section 1. The exact constants and the theorem numbers are not checked
    against the source.
*   **Our claims.** none
*   **Beyond the Setup.** nothing: the strategy set of all $k$-sets of
    facilities is `Finset.powersetCard k Finset.univ`.

## Proposals

*   None: no candidate has been developed on this domain yet. The parts
    "Beyond the Setup" above name the definitions that a claim on each
    question would need.
