# Reviewer's literature search: symmetric_max_cost_exact

Written before reading `evidence.md`, `summary.md`, `sources.json`, the
proof, the refutation report or `domains/affine_congestion/frontier.md`. I
had read only `claim.md` and the claim unit.

## The question

The pure price of anarchy of the maximum social cost `Max = max_i c_i` of
symmetric atomic unweighted congestion games with affine latencies
`a_e k + b_e`, as an exact function of the number of players `N`.

## What I searched

Web searches (2026-12-02) for: the max-cost PoA of symmetric linear/affine
congestion games and `(5N+1)/(2N+2)`; follow-ups of Christodoulou and
Koutsoupias, STOC 2005; "egalitarian" social cost in symmetric atomic
congestion games; exact PoA with two players; the "full version" promised by
CK05; Christodoulou's PhD thesis; recent (2020-2026) work on max-cost or
egalitarian PoA in symmetric games; bottleneck/makespan variants.

## Texts I read (downloaded PDFs, in the run directory)

1.  G. Christodoulou, E. Koutsoupias, *The price of anarchy of finite
    congestion games*, STOC 2005, pp. 67-73, DOI 10.1145/1060590.1060600.
    STOC version read from
    https://www.math.uwaterloo.ca/~cswamy/courses/co759/agt-material/christodoulouk-atcongstoc.pdf
    (identical file at the CMU course page). Read in full for the linear
    case.
    *   Table 1: symmetric MAX listed as `(5N+1)/(2N+2) ··· 5/2`, an open
        range; symmetric SUM `(5N-2)/(2N+1)`.
    *   Theorem 7: symmetric max-cost PoA at most `5/2`. Proof: player 1
        switches to every `P_j`, sum, Lemma 1, then Theorem 1 (sum PoA
        `5/2`).
    *   Theorem 8: instances with PoA `(5N+1)/(2N+2)` for max cost; the
        construction sets `α2 = (N-3)α1`, so it needs `N >= 3` (and at
        `N = 3` it has `α2 = 0`).
    *   Section 1: "We don't know if this is true for the symmetric case as
        well" (network games), not about the max gap.
2.  The authors' version of the same paper (11 pp.),
    https://www.cs.ox.ac.uk/people/elias.koutsoupias/Personal/Papers/paper-ck05.pdf
    (identical file at https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf).
    Read in full for the linear case.
    *   Theorem 3: symmetric instances with PoA `(5N-2)/(2N+1)` "for both
        the maximum and the average social cost".
    *   Theorem 6: symmetric max PoA at most `5/2`, same proof as above.
    *   After Theorem 6: "In fact, the exact price of anarchy is
        (5N + 1)/(2N + 2), something less than 5/2, but we leave the
        details for the full version of this work." No proof.
    *   Section 3.1: "It is not hard to show that for N = 2 players, the
        price of anarchy is exactly 2" (average cost, asymmetric).
3.  G. Christodoulou, E. Koutsoupias, P. Spirakis, *On the performance of
    approximate equilibria in congestion games* (Algorithmica 2011),
    https://www.cs.ox.ac.uk/people/elias.koutsoupias/Personal/Papers/paper-cks11.pdf.
    Searched for symmetric/max-cost results: none; it treats the sum cost
    of approximate equilibria.
4.  J. van den Bosse, M. Uetz, M. Walter, *Exact price of anarchy for
    weighted congestion games with two players*, arXiv:2203.01740.
    Sum social cost only; it quotes `(5n-2)/(2n+1)` for symmetric games
    with sum cost [CK05] and its tightness for network games. Nothing on
    the max cost.
5.  P. Kleer, G. Schäfer, *Tight inefficiency bounds for
    perception-parameterized affine congestion games*, arXiv:1701.07614v1.
    Sum-type social cost; nothing on the max cost of symmetric games.

## Seen in search results, not read in full

*   G. Christodoulou, E. Koutsoupias, *On the price of anarchy and stability
    of correlated equilibria of linear congestion games* (ESA 2005): sum
    cost of correlated equilibria, by its abstract.
*   de Keijzer, Schäfer, Telelis, linear bottleneck congestion games (TOCS):
    a different objective (max facility latency), by its abstract.
*   Correa et al., sequential PoA papers: sum cost.
*   A full version of CK05, or Christodoulou's PhD thesis (Athens, c. 2006),
    which could hold the promised proof: I found neither online.

## Conclusion of the search

*   Strongest published upper bound found: `5/2` for every `N` (CK05,
    Theorem 7 / authors' version Theorem 6).
*   Strongest published lower bound found: `(5N+1)/(2N+2)` for `N >= 3`
    (CK05, Theorem 8); for `N = 2`, `(5N-2)/(2N+1) = 8/5` (authors'
    version, Theorem 3, which states it for the max cost too); for `N = 1`,
    trivially `1`.
*   The exact value `(5N+1)/(2N+2)` is asserted without proof in the
    authors' version, and CK05's Table 1 leaves the range open. I found no
    published proof of it, and no follow-up that closes the gap. The
    residual risk is an unpublished or hard-to-find full version or thesis
    chapter; I could not find one.
*   I found no source that gives the values at `N = 1` and `N = 2`.
