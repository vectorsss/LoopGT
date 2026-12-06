# Review of the survey of `affine_congestion`

Reviewer run `20261206T130132Z-reviewer-claude-code-d571`, unattended. I
followed `agents/prompts/survey_review.md`. I read `AGENTS.md`,
`agents/review_examples/negative_examples.md`, `Setup.lean`, `findings.md`,
the statement file `Claims/SymmetricMaxCostExact.lean`, the files
`result.json`, `summary.md` and `review.md` of `results/symmetric_max_cost_exact/`,
`frontier.md`, the register `questions.json`, and the challenge reviews in
`domains/affine_congestion/challenges/`. I did not look for the survey's order.

The register holds six of the eight questions in the file:
`max_cost_sqrt_constant`, `max_cost_strategy_size`,
`affine_series_parallel_symmetric`, `graphic_matroid_symmetric_n_players`,
`paving_matroid_symmetric` and `k_uniform_symmetric`. I keep all of them, as
the procedure requires, and note below what is wrong with each. The two new
questions are `max_cost_series_parallel_symmetric` and
`sequential_poa_n_players`. Both pass the four checks, so I keep both. The
survey retired `max_cost_symmetric_n_players` as `answered` by
`symmetric_max_cost_exact`. That is right: the claim's statement proves the
exact value for every $N$ (verified, `INCREMENTAL`, review level `agent`).

## Sources I read for this review

I read these texts myself, extracted from PDFs that I fetched into my run
directory:

*   J. Correa, J. de Jong, B. de Keijzer, M. Uetz, *The inefficiency of
    Nash and subgame perfect equilibria for network routing*, Math. Oper.
    Res. 2019, https://doi.org/10.1287/moor.2018.0968, Articles in Advance
    version (dii.uchile.cl copy). I read the abstract, Section 1, Theorems 1
    to 5, the end of Section 6 and Section 7.
*   B. Hao, C. Michini, *Inefficiency of pure Nash equilibria in
    series-parallel network congestion games*, preprint, November 2021
    (optimization-online.org, 8685-1.pdf). I read the abstract, Section 1
    with Theorems 1 to 4 and definitions (1) and (3), related work, and the
    proof of Theorem 4.
*   B. Hao, C. Michini, *Price of anarchy in paving matroid congestion
    games*, manuscript submitted to ACM TEAC (optimization-online.org,
    TEAC_Matroid.pdf). I read the abstract, Section 1 with Theorems 1.1 to
    1.4, the proof of Theorem 1.1, Remark 2 and Section 6. The Crossref
    record of https://doi.org/10.1145/3787968 gives vol. 14, issue 3, 2026,
    pp. 1-25.
*   K. Kolev, *Sequential price of anarchy for atomic congestion games with
    limited number of players*, Master's thesis, University of Twente, 2016
    (essay.utwente.nl/71121). I read the abstract and Section 3.

I could not read these texts, and know them only as the papers above quote
them: Hao and Michini, Math. Program. 203 (2024); the journal version of the
series-parallel max-cost paper, ACM TEAC 12(3) (2024) (Crossref abstract
only); Fotakis, SAGT 2008; Fokkema, Hoeksma and Uetz, SAGT 2024; de Jong,
Kern, Steenhuisen and Uetz, WAOA 2017; de Jong, Klimm and Uetz, SAGT 2016; de
Jong and Uetz, ORL 2019; Gairing, Lücking, Mavronicolas and Monien, PPL 2006;
Bilò, Flammini, Monaco and Moscardelli, Theory Comput. Syst. 2015 (the
open-access copy at ricerca.univaq.it refused the fetch). Where a bound in the
file rests on one of these, I relied on the earlier challenge reviews, which
read them, and say so.

Searches I ran, all with standard or extended web search: the sequential
price of anarchy of affine congestion games after 2019; the leading constant
of the $\Theta(\sqrt{N})$ max-cost bound; the max cost on series-parallel
networks; follow-ups of Fokkema, Hoeksma and Uetz, of Hao and Michini (paving
matroids, series-parallel) and of de Jong et al. ($k$-uniform). None found a
result that answers any of the eight questions.

## `max_cost_strategy_size`

*   **Open.** [CK05], Section 1.2, poses it. My search found no bound between
    $\log N / \log\log N$ and $\sqrt{N}$ that depends on the size $s$ of the
    strategies, and the challenge review of this question found none in an
    extended search. Open.
*   **Bounds.** The upper bound $1 + \sqrt{5N/2}$ is the sealed calibration
    target `maxUpperBound`. The lower bound for $s = 1$ rests on Gairing et
    al. (2006), Theorem 3.1, which I could not read; the challenge review
    read it and checked that the construction has exactly $N = m$ users and
    embeds in the Setup. The remark that the calibration's version of [CK05],
    Theorem 6, has only one player with more than one facility is right and
    useful. It means the lower bound $\sqrt{N}$ needs one long strategy, so
    the question must bound every player's strategies, which it does.
*   **Precise.** Yes, but the answer is an order of growth in $N$ and $s$,
    not a number. The challenge states it through the exponent of $N$ at
    fixed $s$, which is a fair reading.
*   **This model.** The model itself: a condition on `Game.strategies`.
*   **For the next survey.** The case $s = 1$ with $b_{e} > 0$ is listed as
    having no bound beyond [CK05]. Before the next survey repeats that, check
    whether a constant term can be absorbed into the related-links argument
    of Gairing et al., Theorem 4.2. I did not settle this.

## `sequential_poa_n_players` (new)

*   **Open.** Correa et al. (2019) pose it at the end of Section 6: "Whether
    instances can be constructed where the sequential price of anarchy is
    asymptotically worse than $\sqrt{n}$ remains open." I read this. Their
    introduction says that "the only known upper bound on the SPoA for an
    arbitrary number of players is—trivially—the number of players, n." My
    searches, one of them extended, found no later bound for unweighted
    affine congestion games. Results that grow linearly in $n$ exist, but
    for other models, such as unrelated machine scheduling (Chen et al.,
    arXiv:1611.04159, known to me from its search abstract only). Open.
*   **Bounds.** Checked in the text:
    *   Lower bound: Theorem 5 says the SPoA of symmetric network routing
        games with linear costs is not bounded by any constant. The remark
        after its proof takes $p = x\sqrt{x}$, $n = 6x^{2}$, and gets
        $\mathrm{SPoA} \ge x/8 = \sqrt{n}/(8\sqrt{6})$. Right. The file says
        "for infinitely many $N$" ($N = 6x^{2}$ with $x \ge 4$ a square),
        which is what the paper proves. It extends to every $N$ by adding,
        last in the order, players that each have a private facility with
        $a_{e} = b_{e} = 0$. The next survey may say so.
    *   $3/2$ for $N = 2$ and $2 + 63/488 = 1039/488$ for $N = 3$ match
        Correa et al., Section 1 (quoting de Jong and Uetz). I did not read
        de Jong and Uetz myself.
    *   Kolev (2016), Section 3, which I read, gives $2.550915006$ for the
        class of all atomic congestion games with linear latencies and four
        or more players. The file's "above $2.55$" is right; the next survey
        can mark the thesis as read.
    *   Upper bound $N$: quoted correctly from Section 6. The argument
        holds. In a subgame perfect equilibrium, player $i$'s cost is at
        most its cost after deviating to $P_{i}$, whatever the others then
        do. That cost is at most $\sum_{e \in P_{i}} f_{e}(N) \le N
        \sum_{e \in P_{i}} f_{e}(1)$. Summing over $i$ gives at most $N$
        times $\mathrm{Sum}(P)$.
    *   $7/5$ for symmetric games with $N = 2$: Theorem 2, read. It covers
        symmetric affine congestion games, not only networks, as the file
        says.
*   **Precise.** Yes. The class (games of the Setup with $N$ players), the
    worst case over orders and subgame perfect equilibria, and the quantity
    (sum cost against the optimum) are all named. Ties are allowed, so it is
    the worst subgame perfect equilibrium. Correa et al., Section 7, note
    that their bad equilibria rely on ties. A Lean statement must pick the
    worst equilibrium, as the file does.
*   **This model.** A near variant on the axis "time: the order of the
    moves" of `agents/prompts/survey.md`, on the same games. "Beyond the
    Setup" names what is missing correctly. The extensive-form game, its
    strategies and backward induction are substantial new definitions, so a
    challenge needs a Setup of its own.

## `affine_series_parallel_symmetric`

*   **Open.** Hao and Michini (preprint 2021, related work, read) still
    describe the affine case as "between 27/19 and 2". Their paving-matroid
    paper (TEAC 2026, read) does not touch it. No later improvement found.
    Open.
*   **Bounds.** $27/19$ and $2$ confirmed through that quote. $4/3$ on
    extension-parallel networks (Fotakis) is quoted the same way there. The
    $15/11$ of Fotakis and the quote "It remains open whether this gap can be
    closed or further reduced" come from the Math. Program. paper, which I
    did not read. The challenge review read the preprint of 30 September
    2021. The value $(5N - 2)/(2N + 1)$ on general networks is Correa et al.
    (2019), Theorem 1, which I read: "The price of anarchy of symmetric
    linear network routing games with n players equals (5n − 2)/(2n + 1)."
    Right.
*   **Precise.** Yes. Note that the lower bound $27/19$ is only reached as
    $N \to \infty$, so the question is about the supremum over all $N$; the
    challenge reads it that way.
*   **This model.** A near variant (structure of the strategies). Nothing
    wrong.

## `graphic_matroid_symmetric_n_players`

*   **Open.** Hao and Michini, TEAC 2026, Section 6 (read): "for arbitrary
    $N$ or different delay functions we don't know whether the worst-case
    PoA of symmetric congestion games can be achieved by symmetric matroid
    congestion games." Confirmed. No follow-up of Fokkema, Hoeksma and Uetz
    found. Open.
*   **Bounds.** I did not read Fokkema, Hoeksma and Uetz. The arithmetic of
    the file checks: $10N^{2}/(4N^{2} + 6N) = 5N/(2N + 3)$ gives $25/13
    \approx 1.923$, $2$, $35/17 \approx 2.059$ and $40/19 \approx 2.105$ for
    $N = 5, \dots, 8$. These are below $(5N - 2)/(2N + 1)$, which is $23/11
    \approx 2.091$ at $N = 5$. The TEAC paper confirms that $N = 2, 3, 4$ and
    $N \to \infty$ reach the symmetric bound.
*   **Precise.** Yes, with one point for the next survey. Their Theorem 4,
    as the file reports it, says that no finite graph attains $(5N - 2)/(2N +
    1)$ exactly. So "equal to" must be read as the supremum, as the
    challenge does. The file could say "approached" in place of "equal to".
*   **This model.** A near variant. Nothing wrong.

## `paving_matroid_symmetric`

*   **Open.** The authors conjecture that their upper bound is not tight
    (Remark 2, Section 6: "There is still a gap between our upper and lower
    bounds"). Read. No follow-up found. Open.
*   **Bounds.** Theorem 1.1: $13/9$ by an instance with $N = 6$, cost $26$
    against $18$ (read). Theorem 1.3: $17/7$ (read). The citation, ACM TEAC
    14(3) (2026), DOI 10.1145/3787968, matches Crossref. Right.
*   **Precise.** Yes. The definition of paving matroid in the file (every
    circuit has at least as many elements as the rank) is the standard one.
*   **This model.** A near variant. Nothing wrong.

## `max_cost_sqrt_constant`

*   **Open.** No improvement of either constant found, by me or by the
    challenge review. The gap $1 \le c \le \sqrt{5/2}$ follows from [CK05],
    Theorems 5 and 6, both proved as sealed calibration targets. No paper
    poses this question explicitly. It is a gap between known bounds, which
    `agents/prompts/survey.md` allows.
*   **Bounds.** Right, and the note on the square root in the last line of
    Theorem 5 agrees with the challenge review. For $N$ not of the form
    $k^{2} - k + 1$, the lower bound follows by padding with idle players,
    as the challenge review says. The file could state this.
*   **Precise.** Yes. It is on the Setup itself, with nothing beyond it.
*   **This model.** The model itself.

## `k_uniform_symmetric`

*   **Open.** The open problem of de Jong et al. (2018), Section 7, about
    few players, is quoted from their paper, which I did not read. Hao and
    Michini, TEAC 2026, Section 1 (read), repeat that the worst case "cannot
    exceed 1.4131 and it is equal 1.35188 when the number of players goes to
    infinity". No answer for finite $N$ found. Open.
*   **Bounds.** As the file says, the bound $1.4131$ is a sketch, not a
    numbered theorem. The file says so honestly, and names $28/13$ as the
    best numbered theorem. $4/3$ for $k = 1$ is quoted, not read.
*   **Precise.** The question "as a function of $N$ and $k$" is broad; its
    sharp part is whether the supremum over all $N$ is above $1.35188$. The
    challenge states it as two bounds on the worst case over all $N$ and
    $k$, which is precise. For the next survey: say that the question is the
    worst case over all $N$ and $k$, which the challenge states.
*   **This model.** A near variant, in the Setup with no new definitions.
*   **Weight.** The gap is narrow, about $1.352$ to $1.413$, and an answer
    would move a constant in a narrow class. That is why it ranks low.

## `max_cost_series_parallel_symmetric` (new)

*   **Open.** Hao and Michini (preprint 2021) study the maximum cost on
    series-parallel networks and give no affine value. My search found no
    later bound. Open, but no paper poses the affine case as a question. It
    comes from the gap between the bounds.
*   **Bounds.** Checked in the preprint:
    *   Theorem 3 gives $y(D) z(D)$ with $y(D) = \sup ((x+1)d(x+1) -
        xd(x))/d(x)$ and $z(D) = \sup d(x+1)/d(x)$. For affine $d$, both
        suprema are reached at $x = 1$ and $b = 0$: $y = 3$ and $z = 2$, so
        the bound is $6$. The file is right that it is weaker than $5/2$.
    *   Theorem 4 holds as the file states it. The proof composes $N$
        copies in series and gives player $i$ the path of player $j(i)$ in
        copy $j$. So it keeps the number of players $N$. With Theorem 2 of
        the Math. Program. paper, it gives $27/19 - \varepsilon$ for the
        maximum cost as $N \to \infty$.
    *   The upper bound $(5N + 1)/(2N + 2)$ from `symmetric_max_cost_exact`
        holds for this class: a path is a set of edges, so these games are
        symmetric games of the Setup. It is listed under "Our claims", as
        it should be.
    *   The journal version (TEAC 12(3), 2024) may contain more, and I read
        only its Crossref abstract. Its abstract gives no affine value for
        the maximum cost.
*   **Precise.** Yes: the class, the quantity and the dependence on $N$ are
    named.
*   **This model.** A near variant on two axes: the network structure, and
    the quantity is the maximum cost. Fine.
*   **Weight.** It shares its definitions with
    `affine_series_parallel_symmetric`. By Theorem 4, any better lower bound
    on the sum transfers to it, so much of its interest depends on that
    question. Hao and Michini show that on extension-parallel networks every
    equilibrium is optimal for the maximum cost, and on series-parallel
    networks it is not. That makes the affine value a fair question, but a
    derived one. I rank it last.

## Order

My reasons, most important first:

1.  `max_cost_strategy_size`: posed by the source itself, open for twenty
    years. On the Setup with no new definition. The answer is an order of
    growth, not a constant.
2.  `sequential_poa_n_players`: explicitly posed. The gap is between orders
    of growth, $\sqrt{N}$ against $N$. It needs a new model of play, which
    lowers its rank only a little.
3.  `affine_series_parallel_symmetric`: a well-known gap ($27/19$ to $2$)
    that a Math. Program. paper leaves open, on a standard network class.
4.  `graphic_matroid_symmetric_n_players`: posed by two groups. The answer
    is per-$N$ constants.
5.  `paving_matroid_symmetric`: a wide gap on a broad class, posed by the
    authors.
6.  `max_cost_sqrt_constant`: a leading constant on the model itself, a
    known gap that no paper poses.
7.  `k_uniform_symmetric`: posed, but the gap is narrow.
8.  `max_cost_series_parallel_symmetric`: a derived question, largely tied
    to question 3 by Theorem 4.

```json
[
  {"id": "max_cost_strategy_size", "verdict": "keep"},
  {"id": "sequential_poa_n_players", "verdict": "keep"},
  {"id": "affine_series_parallel_symmetric", "verdict": "keep"},
  {"id": "graphic_matroid_symmetric_n_players", "verdict": "keep"},
  {"id": "paving_matroid_symmetric", "verdict": "keep"},
  {"id": "max_cost_sqrt_constant", "verdict": "keep"},
  {"id": "k_uniform_symmetric", "verdict": "keep"},
  {"id": "max_cost_series_parallel_symmetric", "verdict": "keep"}
]
```

## Merged order

Written by the survey pipeline: the order of `frontier.md` is the sum of each question's places in the survey's order and in this review's, ties by the survey's.

| Question | Survey | Review | Now |
|---|---|---|---|
| `max_cost_strategy_size` | 2 | 1 | 1 |
| `affine_series_parallel_symmetric` | 3 | 3 | 2 |
| `sequential_poa_n_players` | 4 | 2 | 3 |
| `max_cost_sqrt_constant` | 1 | 6 | 4 |
| `graphic_matroid_symmetric_n_players` | 5 | 4 | 5 |
| `paving_matroid_symmetric` | 6 | 5 | 6 |
| `k_uniform_symmetric` | 7 | 7 | 7 |
| `max_cost_series_parallel_symmetric` | 8 | 8 | 8 |
