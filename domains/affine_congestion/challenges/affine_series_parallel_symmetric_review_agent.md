# Challenge review: `affine_congestion@affine_series_parallel_symmetric`

Run: `runs/20261202T143741Z-setup_reviewer-claude-code-75e6` (Setup Reviewer,
unattended). Notes written before the Lean file was opened:
`notes_question.md` (what a faithful statement must say) and
`notes_baselines.md` (the baselines, from the cited source), both in the run
directory.

Files reviewed:

*   `domains/affine_congestion/challenges/affine_series_parallel_symmetric.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/AffineSeriesParallelSymmetric.lean`

Source read:

*   B. Hao and C. Michini, *The Price of Anarchy in Series-Parallel Network
    Congestion Games*, preprint of 30 September 2021,
    https://optimization-online.org/wp-content/uploads/2020/11/8108.pdf
    (downloaded, read with pdftotext): Sections 1, 2, 5 and 6 in full, the
    statements and the start of Section 3 (Theorem 3, Corollary 4, how
    inequality (1) gives the bound 2), Section 4 not read. Reference [15]
    (Fotakis, Algorithmic Game Theory, SAGT 2008, pp. 33-45) was checked in
    the list of references.
*   Crossref for DOI 10.1007/s10107-022-01803-w: title, authors Bainian Hao
    and Carla Michini, *Mathematical Programming* 203, pp. 499-529; online
    2022, the volume is 2024. The journal text was not opened (paywalled), so
    the theorem numbers are checked against the preprint only, and both files
    say that they use the preprint's numbering.
*   A web search for later bounds (Hao-Michini, Springer, optimization-online,
    and related pages) found nothing better than 27/19 and 2 for affine delays.

Checks run:

*   `lake build LoopGT.Domains.AffineCongestion.Challenges.AffineSeriesParallelSymmetric`:
    build completed successfully.
*   `loopgt.core.challenges.load(...)`: the JSON file parses; kind `bound`,
    both sides `Rat`, `RaisesLowerBoundInLimit` (lower) and `LowersUpperBound`
    (upper), no certificate.
*   `ci.gate.lean_lint.findings` on the Lean file: none.
*   `python -m loopgt selftest affine_congestion`: checkers pass their
    fixtures. `python -m loopgt status`: ledger OK.
    `python -m loopgt freeze check`: frozen files OK.

## The question and the statement

Q4 asks for the pure price of anarchy of the sum social cost of symmetric
network congestion games on two-terminal series-parallel networks with affine
latencies. My notes asked for: unweighted players, `N ≥ 1`; facilities equal
to the edges of a directed series-parallel `(s, t)`-multigraph built by the
recursion of [HM], Section 2; every player's strategy set equal to all
`(s, t)`-paths; `d_e(x) = a_e x + b_e` with `a_e, b_e ≥ 0`; pure Nash equilibria
with weak inequalities; the ratio of the worst PNE to the optimum over states;
a lower side in the limit (27/19 is not attained by a known instance) and an
upper side over all instances.

Definitions, unfolded:

*   `IsSeriesParallelPaths E paths` (inductive). `edge e`: edge set `{e}`,
    paths `{{e}}`. `series`: disjoint edge sets, paths `image₂ (· ∪ ·)`.
    `parallel`: disjoint edge sets, paths `paths₁ ∪ paths₂`. This is the
    recursion of [HM], Section 2 ("a single edge (s, t) or ... two
    series-parallel networks composed either in series or in parallel"),
    with the path set computed along it. I checked both directions: every
    series-parallel network, with its edges numbered, gives a derivation by
    structural induction (in a series composition the junction is a cut
    vertex every `(s, t)`-path passes once; in a parallel composition the
    parts share only `s` and `t`); every derivation is realised by the network
    built along it. Writing a path as its edge set is faithful: paths in a
    series-parallel network are simple and acyclic ([HM], Section 2, "every
    flow ... is acyclic"), so the edge set determines the path, and the path
    cost `Σ_{e ∈ p} d_e(f_e)` is the Setup's `cost`. The disjoint unions make
    `p₁ ∪ p₂` injective and keep `paths₁`, `paths₂` apart, so no strategy is
    lost. Parallel edges are allowed (the parallel composition of two single
    edges), as in [HM]. Fotakis's example (Fig. 1 of [HM]) is
    `((e1 ∥ e4) ∘ (e2 ∥ e5) ∘ (e3 ∥ e6)) ∥ e7`, in the class. Right.
*   `IsSeriesParallelNetworkGame G := ∃ paths, IsSeriesParallelPaths univ paths
    ∧ ∀ i, G.strategies i = paths`: every facility is an edge of the network
    and every player has the whole path set; symmetry is included. This is
    [HM], Section 2, "The strategy set X^i of player i is the set P of
    (s, t)-paths in G". Right.
*   Latencies, players, PNE, social cost: the sealed Setup's `Valid`
    (`a_e, b_e ≥ 0`, real; `numPlayers ≥ 1`; strategies nonempty, automatic
    here), `IsPureNash` (unilateral deviation to any strategy, weak
    inequality), `sumCost` (sum of the players' costs = `Σ_e f_e d_e(f_e)`).
    These are [HM], Section 2: affine delays with `a_e ≥ 0, b_e ≥ 0`, PNE with
    `≤`, `cost(f) = Σ_e f_e d_e(f_e)`, the optimum over integral flows of
    value `N`, that is over states. Right.
*   `sumExceeds G r := ∃ A PNE, ∃ P profile, r * Sum(P) < Sum(A)`: for
    `r ≥ 0` and `opt > 0` this is `PoA(G) > r`, [HM]'s "maximum ratio
    cost(f)/cost(o)". Monotone as required by `LoopGT.Core`: on a valid game
    `Sum(P) ≥ 0`, so `r' ≤ r` and `r * Sum(P) < Sum(A)` give
    `r' * Sum(P) < Sum(A)`; `exceeds i b` gets weaker as `b` decreases. Right.
*   `lower c := RaisesLowerBoundInLimit family IsSeriesParallelNetworkGame
    sumExceeds c (27/19)`: `27/19 < c` and every `b < c` is exceeded by a valid
    series-parallel symmetric game; that is `PoA_SP ≥ c` with `c > 27/19`.
    The limit form matches Theorem 2 (`27/19 - ε`, `ε → 0` as `N → ∞`) and
    is the right requirement for an improvement that may also be reached only
    in the limit. Right.
*   `upper c := LowersUpperBound family IsSeriesParallelNetworkGame sumExceeds
    c 2`: `c < 2` and no valid game of the class, no PNE `A` and no profile `P`
    have `Sum(A) > c * Sum(P)`; that is `PoA_SP ≤ c` with `c < 2`. Right.

Non-triviality. The condition admits many valid games (one player on one edge
with `a = b = 0`; Fotakis's 3-player game with ratio 15/11; the instances of
Theorem 2), so `upper` is not vacuous, and by Theorem 2 no `c < 27/19` can
satisfy it. The quantity is not constant: the one-edge game has ratio 1, the
Fotakis game 15/11. `lower c` needs instances with ratio near `c`, which a
trivial game does not give.

Imports: `LoopGT.Domains.AffineCongestion.Setup` only (which imports
`LoopGT.Core` and Mathlib). The new definitions are in the challenge's own
namespace. Right.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| lower (`RaisesLowerBoundInLimit`, `Rat`) | `lowerBaseline = 27/19`, in the limit | [HM], Theorem 2: PoA `≥ 27/19 - ε`, `ε → 0` as `N → ∞`; proof in Section 5. I re-derived the optimum: (39)-(40) give `cost(h) ≤ 1 + l²√r - √r + r - lr + O(ε)`, minimised at `√r = 2/3`, `l = 1/3` with value `19/27`, so `cost(f)/cost(o) → 27/19`. Same class: symmetric, series-parallel, affine (here linear, `b_e = 0`, `a_e ≥ 0`). | right |
| upper (`LowersUpperBound`, `Rat`) | `upperBaseline = 2` | [HM], Theorem 1: "Suppose that G is a series-parallel (s, t)-graph and that the delay functions are affine. Then the PoA is at most 2." Proof: inequality (1) with `β = 1/4` and Corollary 4 (`Δ(f, o) ≤ cost(f)/4`), Sections 3 and 4. Same hypotheses (symmetric model of Section 2, `a_e, b_e ≥ 0`). | right |

The JSON citations (authors, title, *Math. Program.* 203, pp. 499-529, 2024,
DOI, preprint link and date, theorem numbers marked as the preprint's) agree
with Crossref and with the preprint. The Lean docstrings quote Theorems 1 and
2 word for word from the preprint, and the attribution of 15/11 to Fotakis,
SAGT 2008, matches [HM]'s reference [15].

## Required changes

none

## Suggestions

none

## Open choices

1.  How "series-parallel network" is encoded: by an inductive predicate on the
    edge set and the set of `(s, t)`-paths, each path as its edge set, instead
    of a graph with nodes. Faithful for the reasons above; it is the one
    definition the challenge adds to the sealed Setup.
2.  The facilities are exactly the edges of the network (`E = univ`); a game
    with extra unused facilities is outside the class. Such facilities change
    no cost, so the PoA of the class is the same either way.
3.  One class for all `N ≥ 1` at once, rather than a bound for each `N`; the
    question asks for the PoA of the class and Theorem 2 is a limit in `N`.
4.  A game whose optimum costs `0` has no value above any `r ≥ 0` (the sealed
    Setup's convention for `0/0`); [HM] does not define the ratio there.
5.  Real latency coefficients, as in the Setup; [HM] allows real `a_e, b_e`,
    and its construction in Section 5 uses real slopes.

## Doubts for a human

*   The theorem numbers were checked against the preprint of 30 September
    2021 only; the journal version (paywalled) was not opened. Both files say
    that they use the preprint's numbering, so the citation is right as
    written; a human with access may confirm that the journal keeps
    Theorems 1 and 2 and Section 5.

VERDICT: APPROVE
