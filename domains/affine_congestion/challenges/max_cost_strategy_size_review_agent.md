# Challenge review: `affine_congestion@max_cost_strategy_size`

Run: `runs/20261202T142303Z-setup_reviewer-claude-code-bb82` (Setup Reviewer,
unattended). Notes written before the Lean file was opened:
`notes_step1_question.md` (what a faithful statement must say) and
`notes_step2_baselines.md` (the baselines, from the cited sources), both in
the run directory.

Files reviewed:

*   `domains/affine_congestion/challenges/max_cost_strategy_size.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostStrategySize.lean`

Sources read:

*   [CK05] proceedings, `notes/sources/ck2005.pdf`: Section 1.2 (the question),
    Section 2 (model, price of anarchy), Section 3.3 (Theorems 5 and 6) and the
    references. The authors' version,
    https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf: the same theorem is
    its Theorem 4, and the last line of its proof reads
    `c_1(A) ≤ (1 + √(5/2 N)) Max(P)`.
*   M. Gairing, T. Lücking, M. Mavronicolas, B. Monien, *The Price of Anarchy
    for Restricted Parallel Links*, Parallel Processing Letters 16(1),
    117-131, 2006: the authors' copy,
    https://www.csc.liv.ac.uk/~gairing/publications/2006-ppl_restricted.pdf,
    Sections 1 to 3 and 5 (the publisher page refuses automated fetches).
    Crossref confirms the title, authors, volume, issue, pages 117-131 and year
    for DOI 10.1142/S0129626406002514.
*   Their STOC 2004 paper, *Computing Nash equilibria for scheduling on
    restricted parallel links*, pp. 613-622, the copy at
    https://www2.cs.ucy.ac.cy/~mavronic/pdf/GLMM04.pdf, Section 5 (Example 5.1,
    Lemma 5.1). Crossref confirms DOI 10.1145/1007352.1007446 for it. It is
    reference [10] of [CK05].

Checks run:

*   `lake build LoopGT.Domains.AffineCongestion.Challenges.MaxCostStrategySize`:
    build completed successfully.
*   `loopgt.core.challenges.load(...)`: the JSON file parses; kind `bound`,
    both sides `Rat`, `RaisesLowerBoundInLimit` (lower) and `LowersUpperBound`
    (upper), no certificate.
*   `python -m loopgt status`: ledger OK. `python -m loopgt freeze check`:
    frozen files OK.

## The question and the statement

Q3 asks, for the games of the Setup whose strategies all have at most `s`
facilities, for `PoA(N, s)`, the pure price of anarchy of the maximum social
cost, as a function of `N` and `s`. One rational value cannot state a function
of two variables, so the challenge asks for one number that the published
bounds leave open: the polynomial exponent of `PoA(N, s)` in `N` at bounded
strategy size, `γ* = sup_s limsup_N log PoA(N, s) / log N`, between the
published `0` (singleton strategies, `Θ(log N / log log N) = N^{o(1)}`) and
`1/2` ([CK05], Theorem 5, every `s`). This is the scalarisation my step-1 notes
expected, and the module docstring says what it leaves out (the dependence of
`γ(s)` on `s` and the regime `s = s(N)`).

Definitions, unfolded:

*   `StrategySizeAtMost s G := ∀ i, ∀ S ∈ G.strategies i, S.card ≤ s`: every
    strategy of every player, not only those played. Right.
*   `scaledMaxExceeds g G r := maxExceeds G (n^r * e^{g n})`, `n` the number of
    players of `G`; `maxExceeds G t` says some pure Nash equilibrium `A` and
    some profile `P` satisfy `t * Max(P) < Max(A)` (Setup, sealed). On a valid
    game this is "the ratio of `G` is above `t`": a profile with `Max(P) = 0`
    forces `a_e = b_e = 0` on every facility of every `P_i` (each is used), so a
    deviation to `P_i` costs `0` and every pure Nash equilibrium has
    `Max(A) = 0`; the ratio is never infinite.
*   `IsLittleOLog g := g N / log N → 0`, so `e^{g N} = N^{o(1)}`; finitely many
    values of `g` are free.
*   `lower c` unfolds to: some `s`, some `g = o(log N)`, and for every `N ≥ 1`,
    `0 < c` and every `b < c` is exceeded by a valid game with `N` players and
    strategies of size at most `s` at the threshold `N^b e^{g N}`. That is
    `PoA(N, s) ≥ N^c e^{g N}` for every `N ≥ 1`, so
    `liminf_N log PoA(N, s) / log N ≥ c` for one fixed `s`, which implies
    `γ* ≥ c`. Conversely, if `log PoA(N, s) / log N → γ(s) = c`, then
    `g N := log PoA(N, s) − c log N` (lowered at `N = 1`) witnesses it, since
    `PoA(N, s)` is finite (Setup calibration, `≤ 1 + √(5N/2)`) and at least `1`
    for `s ≥ 1`. A better lower bound means a positive exponent already at
    bounded size: right.
*   `upper c` unfolds to: `c < 1/2` and for every `s` some `g = o(log N)` (it
    may depend on `s`) with `Max(A) ≤ n^c e^{g n} Max(P)` for every valid game
    with strategies of size at most `s`, every pure Nash equilibrium `A` and
    every profile `P`. That is `γ(s) ≤ c` for every `s`, so `γ* ≤ c`.
    Conversely `g N := max 0 (log PoA(N, s) − c log N)` witnesses it when
    `γ(s) ≤ c`. A better upper bound means a smaller exponent for every bounded
    size: right. `upper 0` is allowed and would say that bounded strategies
    keep the price of anarchy at `N^{o(1)}`.
*   The two sides are dual: the lower side is the stronger "for all `N`"
    (liminf) form, and the upper side the limsup form, so no pair of solutions
    can contradict each other, and both hold exactly at `γ* = c` when the
    limits exist and the supremum is attained, as the docstring says.
*   Monotonicity (`lean/LoopGT/Core.lean`): on a valid game `n ≥ 1`, so
    `r ↦ n^r` is nondecreasing and `e^{g n} > 0`; and `maxExceeds G t` gets
    weaker as `t` decreases because `Max(P) ≥ 0` (`a_e, b_e ≥ 0`). So
    `scaledMaxExceeds g G r` gets weaker as `r` decreases. The docstring states
    this argument correctly.
*   No trivial solution. `lower`: `s = 0` makes every cost `0` and nothing is
    exceeded, so a solution needs `s ≥ 1` and a ratio growing like `N^c` at a
    size that does not grow with `N`; the Theorem 6 construction of [CK05] has
    strategies of size `k ≈ √N`, so at fixed `s` it gives the constant ratio
    `s` only (padding with dummy players, each alone on a facility with
    `a_e = b_e = 0`, keeps it constant). `upper`: no `c < 0` can hold (a
    one-player game with a positive cost has ratio `1`, so `g n ≥ log n`
    would be needed); the condition `StrategySizeAtMost s` admits a valid game
    for every `s` (one player whose only strategy is `∅` has size `0`), so
    `LowersUpperBound` is not vacuous for any `s`. The quantity is not
    constant.
*   The vacuity rule of the audit does not apply to a solution
    (`docs/verification.md`): this review judges it, above.
*   Imports: only `LoopGT.Domains.AffineCongestion.Setup` (which brings the
    Core and Mathlib). The Setup is sealed.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| lower (`RaisesLowerBoundInLimit`, `Rat`) | `lowerBaseline = 0` | Gairing et al., PPL 2006, Theorem 3.1: identical users on identical links (in the Setup: singleton strategies, `a_e = 1`, `b_e = 0`), pure Nash equilibria, makespan; `PoA > Γ^{-1}(m) − 2 = Ω(lg m / lg lg m)`. The construction has exactly `n = m` users (`|U_0| = p = |M_0| + |M_1|`, `|U_k| = |M_{k+1}|`), so this is `Ω(log N / log log N) = N^{o(1)}`: exponent `0`. Same construction as STOC 2004, Example 5.1 / Lemma 5.1. | right |
| upper (`LowersUpperBound`, `Rat`) | `upperBaseline = 1/2` | [CK05] Theorem 5 (authors' version Theorem 4): `O(√N)` for strategies of any size, last line of the proof `c_1(A) ≤ (1 + √(5N/2)) Max(P)`, which the sealed calibration `Stmt_maxUpperBound` proves with affine latencies (`Lemmas/UpperBounds.lean`). Exponent `1/2` for every `s`. | right |

The embedding of the lower baseline into the Setup is exact: a user's allowed
links become singleton strategies, the satisfied-user condition
`IC_i(L) ≤ Δ_j(L) + 1` is the Setup's weak Nash inequality, and the makespan
`max_j Δ_j(L)` equals `max_i c_i(L)` because the link of largest load `p` is
used. The baseline `0` is also what `PoA ≥ 1` gives; it is nevertheless the
best published exponent at bounded size, since no published lower bound at a
fixed strategy size grows polynomially in `N`.

Citations in the JSON file and the docstrings: authors, titles, venues, years,
pages, theorem numbers in both versions of [CK05], Lemma 5.1 of STOC 2004,
reference [10] of [CK05], and the links (both DOIs resolve per Crossref; the
two authors' PDFs open) are right. The remark on Gairing et al., Theorem 4.2
(identical users on related links, `PoA < Γ^{-1}(n) + 1`, latency `load / c_j`,
so `b_e = 0` and `s = 1` only) is right, and right not to be a baseline: the
upper side quantifies over every `s` and over `b_e ≥ 0`.

Literature: an extended web search for a bound on the maximum-cost price of
anarchy at bounded strategy size, between `log N / log log N` and `√N`, found
only [CK05] and its copies; no later bound with an exponent in `(0, 1/2)` or
one that depends on `s`. The frontier records none either.

## Required changes

none

## Suggestions

1.  [wording] The docstring of `lowerBaseline` says that the construction of
    Gairing et al. has "`N ≤ 2m` users"; it has exactly `N = m` users
    (`|U_0| = |M_0| + |M_1| = p` and `|U_k| = |M_{k+1}|` for `k ≥ 1`), so
    `PoA > Γ^{-1}(N) − 2`. The weaker statement is true, the exact one is
    clearer.
2.  [wording] The module docstring could say in one line that `PoA(N, s)` is
    nondecreasing in `N` for `s ≥ 1` (a dummy player alone on a facility with
    `a_e = b_e = 0` changes no cost), which is why the "every `N`" form of
    `lower` loses little against a construction that works only on a
    polynomially dense set of `N`, such as `N = k^2 − k + 1`.

## Open choices

*   Scalarisation. The question asks for a function of `N` and `s`; the
    challenge asks for `γ* = sup_s γ(s)`, the exponent of `N` at bounded
    strategy size, with "some fixed `s`" on the lower side and "every `s`"
    with a uniform `c` (and an `s`-dependent `o(log N)` error) on the upper
    side. It does not ask how `γ(s)` depends on `s`, nor about `s` growing
    with `N`; the docstring says so. If `γ(s) < 1/2` for every `s` but
    `γ(s) → 1/2`, the upper side has no solution although the answer to the
    question would be informative; that is a limit of the scalar, not an
    error.
*   The lower side takes the "for every `N ≥ 1`" (liminf) form, the upper side
    the limsup form, as in the sealed sibling `max_cost_sqrt_constant`.
*   The error terms are multiplicative, `e^{g N}` with `g = o(log N)`, so that
    `Θ(log N / log log N)` and constant factors count as exponent `0`.
*   Strategy size counts every strategy of every player (`Σ_i`), not only the
    strategies played; [CK05]'s "number of facilities in each strategy" reads
    that way.
*   Asymmetric games (all valid games), as in [CK05]'s `Θ(√N)` and the
    singleton results it cites.

## Doubts for a human

none

VERDICT: APPROVE
