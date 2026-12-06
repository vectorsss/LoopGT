# Review of the challenge `affine_congestion@max_cost_strategy_size`

Reviewer: Setup Reviewer, run `20261206T135945Z-setup_reviewer-claude-code-178e`
(fresh context, independent of the Modeler). Kind of review: content, with
the calibration.

Unit under review:

*   `domains/affine_congestion/challenges/max_cost_strategy_size.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostStrategySize.lean`
*   `domains/affine_congestion/challenges/max_cost_strategy_size/calibration.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostStrategySize/Calibration.lean`

The sealed Setup (`Setup.lean`) was not reviewed again.

## What I read, and in which order

1.  The question (Q3, `frontier.md`) and [CK05], authors' version
    (https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf), Sections 1 to 3
    in full: Section 1.2 (the open question), Section 2 (model, `Max(A)`,
    pure Nash equilibrium, price of anarchy), Theorem 4 (ACM Theorem 5, the
    `O(√N)` upper bound and the last line of its proof) and Theorem 5 (ACM
    Theorem 6, the `Ω(√N)` construction). My notes on what a faithful
    statement must say were written before I opened the Lean file
    (run directory, `notes/01_question_and_baselines.md`).
2.  The lower baseline: M. Gairing, T. Lücking, M. Mavronicolas and
    B. Monien, *The price of anarchy for restricted parallel links*,
    Parallel Processing Letters 16(1), 2006, authors' copy
    (https://www.csc.liv.ac.uk/~gairing/publications/2006-ppl_restricted.pdf):
    Sections 1 to 3 in full, the statement of Theorem 4.2. Also the
    ALCOM-FT technical report TR-03-159 (December 2003) of their STOC 2004
    paper, where the same construction is Lemma 5.1 (the STOC 2004 text
    itself was not read).
3.  Crossref metadata of the three DOIs: `10.1145/1060590.1060600`,
    `10.1142/S0129626406002514` (pages 117-131, 2006),
    `10.1145/1007352.1007446` (STOC 2004, pages 613-622). The Crossref
    reference list of the ACM version of [CK05] gives reference [10] as
    `10.1145/1007352.1007446`, as the JSON file says (the authors' version
    numbers it [7]).
4.  Then the four files of the unit, `lean/LoopGT/Core.lean` (the
    worst-case predicates) and the Setup.

## The question, and what a faithful statement must say

[CK05], Section 1.2: "An interesting open question is how the price of
anarchy goes from Θ(log N / log log N) to Θ(√N) as a function of the number
of facilities in each strategy." The register asks for `PoA(N, s)`: the
supremum, over the valid games of the Setup with `N` players in which every
strategy `S ∈ Σ_i` of every player has `|S| ≤ s`, over pure Nash equilibria
`A`, of `Max(A) / min_P Max(P)`.

A challenge carries one number per side, so it must scalarise a function of
two variables. The challenge asks for `γ* = sup_s γ(s)`, the polynomial
exponent of `N` at bounded strategy size:

*   `lower c`: `c > 0` and, for some fixed `s` and some `g = o(log N)`, for
    every `N ≥ 1` and every `b < c`, some valid game with exactly `N`
    players and strategies of at most `s` facilities has
    `Max(A) > N^b e^{g N} Max(P)`. That is `PoA(N, s) ≥ N^c e^{g N}` for
    every `N`, i.e. `liminf_N log PoA(N, s) / log N ≥ c` for some `s`.
*   `upper c`: `c < 1/2` and, for every `s`, some `g = o(log N)` gives
    `Max(A) ≤ n^c e^{g n} Max(P)` on every valid game of strategy size at
    most `s`, `n` its number of players. That is
    `limsup_N log PoA(N, s) / log N ≤ c` for every `s`.

I checked by hand that these are the readings: `RaisesLowerBoundInLimit`
unfolds to `0 < c ∧ ∀ b < c, Exceeds …`, which over a fixed `N` is
`PoA(N, s) ≥ N^c e^{g N}`; a liminf `≥ c` gives such a `g`
(`g N = min(0, log PoA(N, s) − c log N) − [N = 1]`), and conversely. The two
sides are consistent: `lower c` and `upper c'` give `c ≤ liminf ≤ limsup ≤
c'`. The quantity is a function of `N` on both sides: `lower` fixes
`G.numPlayers = N` in `SizeClass`, and `upper` scales its threshold with
`G.numPlayers`. Games whose optimum costs `0` raise no division problem:
then every facility of the optimum has `a_e = b_e = 0`, so every
equilibrium costs `0` too.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| `lower`, `RaisesLowerBoundInLimit`, `Rat` | `lowerBaseline = 0` (exponent) | GLMM 2006, Theorem 3.1: for identical users on identical links (singleton strategies, `f_e(k) = k`, games of the Setup with `s = 1`), `PoA > Γ^{-1}(m) − 2 = Ω(log m / log log m)`; the construction has exactly `n = m` users (`|U_0| = p`, `|U_k| = |M_{k+1}|`), equilibrium cost `p`, optimum `1`. So `PoA(N, 1) = Ω(log N / log log N) = N^{o(1)}`: exponent `0`. No published construction at bounded `s` grows polynomially: [CK05] ACM Theorem 6 needs strategies of size `k ≈ √N`. | right |
| `upper`, `LowersUpperBound`, `Rat` | `upperBaseline = 1/2` (exponent) | [CK05], ACM Theorem 5 (authors' Theorem 4), last line of the proof: `c_1(A) ≤ (1 + √(5N/2)) Max(P)`, for strategies of any size. The proof is written for `f(x) = x`; the domain's sealed calibration target `Stmt_maxUpperBound` states and proves `O(√N)` for all valid affine games, so the hypotheses match the Setup. Exponent `1/2`. | right |

Worst-case relation: `scaledMaxExceeds g G r = maxExceeds G (n^r e^{g n})`
gets weaker as `r` decreases on valid games (`n ≥ 1`, so `n^r` is
nondecreasing in `r`; `Max(P) ≥ 0`), as `Core.lean` requires; the two
`monotone` targets state it.

No trivial solution: `lower c` with `c > 0` needs `PoA(N, s) ≥ N^{c − o(1)}`
at a fixed `s`, which no degenerate class gives (`s = 0` exceeds nothing,
target `parameters`); `upper c` with `c < 0` is false (target `upperFloor`),
and the classes of `upper` are nonempty for every `s` (target `parameters`).

Imports: the challenge imports only the Setup (which imports Mathlib and the
Core); the calibration imports only the challenge.

## Definitions and statements

| Definition / statement | Source reference | Verdict | Note |
|---|---|---|---|
| `StrategySizeAtMost s G` | [CK05] §1.2 "number of facilities in each strategy"; §2 `Σ_i ⊆ 2^E` | right | `∀ i, ∀ S ∈ Σ_i, |S| ≤ s`: every strategy of every player, not only the played ones. |
| `SizeClass s N G` | [CK05] §2, `N = {1, …, n}` players | right | Size bound and `G.numPlayers = N` exactly. |
| `lowerBaseline = 0` | GLMM 2006, Thm 3.1 | right | Docstring says the construction has "`N ≤ 2m` users"; it has exactly `N = m` (suggestion 1). |
| `upperBaseline = 1/2` | [CK05] ACM Thm 5 / authors' Thm 4 | right | |
| `scaledMaxExceeds g G r` | [CK05] §2, PoA of `Max`; Setup `maxExceeds` | right | Threshold `n^r e^{g n}` with `n = G.numPlayers`. |
| `IsLittleOLog g` | — | right | `g N / log N → 0`; `e^{g N} = N^{o(1)}`, so constant factors and `Θ(log N / log log N)` count as exponent `0`. |
| `lower c` | question; GLMM Thm 3.1 | right | Some fixed `s`, every `N ≥ 1` (liminf form). |
| `upper c` | question; [CK05] Thm 5 | right | Every `s`, `g` may depend on `s` (limsup form). |
| JSON `lower.baseline` | GLMM 2006 Thm 3.1; STOC 2004 Lemma 5.1; [CK05] ref. [10] | right | Reference [10] is right for the ACM version (Crossref); DOIs, pages, year checked. |
| JSON `upper.baseline` | [CK05] Thm 5 / authors' Thm 4 | right | |
| Module docstring | — | right | "both `lower c` and `upper c` hold exactly when `γ* = c`" needs `0 < c < 1/2` as well (suggestion 2). |

## Calibration targets

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `lowerMonotone` | monotone, lower | `scaledMaxExceeds g` weaker as `r` decreases on valid games, every `g` | right: the side's `exceeds` |
| `upperMonotone` | monotone, upper | same relation, which `upper` uses | right |
| `upperFloor` | floor, upper | `∀ c < 0, ¬ upper c` | right: strict, since `upper 0` is a possible answer; no value below `0` wins. The instance of the proof, `privateLinks N`, is not taken from a source; its ratio `1` follows from [CK05] §2's definition, and the statement names no instance (suggestion 3). |
| `lowerBaselineHolds` | baseline, lower | `ExceedsInLimit` at `lowerBaseline = 0` for `SizeClass 1 N`, every `N ≥ 1`, `g = −1` | right: the published exponent in the challenge's terms (shown from ratio `1`, which suffices for exponent `0`) |
| `knownSqrtInstance` | known | [CK05] ACM Thm 6 at `k = 2`: valid, in `StrategySizeAtMost 2` and `SizeClass 2 3`, every `r < 2` exceeded | right. The source prints `A_i = {f_{1,⌈(i−1)/k⌉}}`, which puts `k` players on a facility of load `k + 1` against `k` on `P_i`, so no equilibrium; `⌈(i−1)/(k−1)⌉` is the reading the proof's text needs. I checked `A = ({0,1},{0},{1})`: costs `(4, 2, 2)`, a weak equilibrium; `P` costs `(2, 2, 2)`. |
| `playersFixed` | distinguish (1) | `SizeClass s 1` exceeds no threshold `≥ 1`; `StrategySizeAtMost 1` contains a game exceeding `1` | right: `gameG3` would break the first conjunct if `SizeClass` dropped `numPlayers = N`; a threshold scaled by `numFacilities` or unscaled would also break it (`r` is free) |
| `sizeAtMost` | distinguish (2) | monotone in `s`; `gameG3` in classes `1` and `2`; `gamePair` not in class `1` | right: rules out "at least" and "exactly" |
| `sizeOfStrategy` | distinguish (3) | `gameG3` in class `1`, exceeds `9/5`, with `|Σ_0| = 2`, `3` facilities, `|⋃ Σ_0| = 2`; `gameTwoLinks ∈ SizeClass 1 1` with `2` facilities | right: rules out each wrong count and `N` = facilities |
| `affineLatencies` | distinguish (4) | `gameIntercept` (`b = 1`) and `gameConstant` (`a = 0, b = 1`) in both classes | right |
| `maxNotSum` | distinguish (5) | `scaledMaxExceeds (log 9/5) gameG3 0` (threshold `9/5`) and `¬ sumExceeds gameG3 (9/5)` | right |
| `asymmetric` | distinguish (6) | `gameG3` valid, in both classes, not symmetric, exceeds `9/5` | right |
| `exceedsRelation` | distinguish (7) | `scaledMaxExceeds g gameG1 r ↔ g 1 < 0`; `gameSlowLink` does not exceed `1` | right: rules out the weak inequality, a free `P`, a free `A`. The fourth variant of the misreading (deviations checked only against strategies of size `≤ s`) cannot be stated: the challenge uses the Setup's `IsPureNash` unchanged and its classes bound every `S ∈ Σ_i` (`sizeAtMost`). |
| `parameters` | distinguish (8) | no valid game with `0` players; `SizeClass s N` inhabited for `s, N ≥ 1`; `StrategySizeAtMost s` inhabited for every `s`; `s = 0` gives no `lower` | right |

Every hypothesis of every target can hold (`r' ≤ r`, `c < 0`, `0 ≤ g 1`,
`1 ≤ s`, `1 ≤ N`), every bound type is inhabited, and no target assumes the
answer on other instances. The calibration has the kinds it needs: a
`monotone` on each side, a `floor` on the upper side, `distinguish`
targets. Each of the eight misreadings is ruled out by its `distinguish`
target. Misreading 1 on the upper side (an unscaled worst case over all
`N`) is not what `upper` states: its threshold is scaled by
`G.numPlayers`, and `upperFloor` could not hold for an unscaled threshold
(it would then say `¬ upper 0`, which is open).

## Builds and checks

*   `lake build LoopGT.Domains.AffineCongestion.Challenges.MaxCostStrategySize`:
    build completed successfully.
*   `lake build LoopGT.Domains.AffineCongestion.Challenges.MaxCostStrategySize.Calibration`:
    build completed successfully.
*   `python -m loopgt selftest affine_congestion`: checkers pass their
    fixtures.
*   `python -m loopgt status`: ledger OK.
*   The audit in the task reports all thirteen targets proved from
    `propext`, `Classical.choice`, `Quot.sound`.

## Required changes

none

## Suggestions

1.  [wording] The docstring of `lowerBaseline` says the construction of
    Gairing et al. has "`N ≤ 2m` users"; it has exactly `N = m`
    (`|U_0| = p = |M_0| + |M_1|`, `|U_k| = |M_{k+1}|` for `k ≥ 1`), so
    `PoA(N, 1) > Γ^{-1}(N) − 2`. True as written, clearer exact.
2.  [wording] The module docstring's "both `lower c` and `upper c` hold
    exactly when `γ* = c`" should add "for `0 < c < 1/2`", since both sides
    require their value to beat the baseline strictly.
3.  [calibration] The `source` of `upperFloor` could cite GLMM 2006,
    Theorem 3.1, whose instances have ratio at least `1` at every `N = m`,
    as a published instance family beside the trivial `privateLinks N`; the
    statement need not change.
4.  [calibration] An optional `ceiling` target `∀ c > 1/2, ¬ lower c`, from
    the domain's `Stmt_maxUpperBound`, would test `lower` itself (its
    quantifiers over `s`, `g` and `N`) rather than only its parts.

## Open choices

*   Scalarisation. The question asks for a function of `N` and `s`; the
    challenge asks for `γ* = sup_s γ(s)`, the exponent of `N` at bounded
    strategy size. It does not ask how `γ(s)` depends on `s`, nor about `s`
    growing with `N`; the docstring says so.
*   Lower side in the liminf form ("for every `N ≥ 1`"), upper side in the
    limsup form, as in the sealed sibling `max_cost_sqrt_constant`. Since
    `PoA(N, s)` is nondecreasing in `N` for `s ≥ 1` (add a player alone on a
    facility with `a_e = b_e = 0`), a construction on a set of `N` with
    consecutive ratios tending to `1`, such as `N = k^2 − k + 1`, still
    gives the liminf form.
*   Multiplicative error `e^{g N}` with `g = o(log N)`: constants and
    `Θ(log N / log log N)` count as exponent `0`. On the upper side `g` may
    depend on `s`.
*   The size bound applies to every strategy in every `Σ_i`, not only to
    the strategies used by `A` and `P` (the misreadings' list notes that the
    worst case is the same).
*   All valid games of the Setup: asymmetric, affine latencies with
    `a_e, b_e ≥ 0`, pure equilibria, `Max` social cost.

## Doubts for a human

1.  Which single number answers the question. [CK05] asks how the price of
    anarchy "goes from Θ(log N / log log N) to Θ(√N) as a function of the
    number of facilities in each strategy", and the √N end needs strategies
    of size about √N. The challenge asks only whether bounded strategy size
    already gives a polynomial price of anarchy. If `γ* = 0`, a solution of
    `upper 0` settles the challenge while the dependence on `s` (for
    example the exponent at `s = N^β`, which [CK05] ACM Theorems 5 and 6
    place in `[β, 1/2]` for `β ≤ 1/2`) stays open. The source does not
    decide this; the owner may want a second challenge for the regime in
    which `s` grows with `N`. This does not make the present statement
    wrong.

VERDICT: APPROVE
