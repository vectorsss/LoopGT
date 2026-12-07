# Review of the challenge `affine_congestion@max_cost_sqrt_constant`

Reviewer: Setup Reviewer, run `20261206T185314Z-setup_reviewer-claude-code-f7e8`
(fresh context, headless).

Unit under review: the content and the calibration together.

*   `domains/affine_congestion/challenges/max_cost_sqrt_constant.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostSqrtConstant.lean`
*   `domains/affine_congestion/challenges/max_cost_sqrt_constant/calibration.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostSqrtConstant/Calibration.lean`

The Setup (`AffineCongestion/Setup.lean`) is sealed and was not reviewed again.

## Procedure

1.  I read the question first and wrote down what a faithful statement must
    say, before I opened any file of the unit (run notes,
    `notes/01_question_and_source.md`). The quantity is `PoA(N)`, the
    supremum over the valid games with exactly `N` players, their pure Nash
    equilibria `A` and the profiles `P` of `Max(A) / Max(P)`. A lower bound
    `c` means `liminf PoA(N)/√N ≥ c`. An upper bound `c` means
    `limsup PoA(N)/√N ≤ c`. The normalisation is the real square root of the
    number of players.
2.  Before I read the Lean file, I read the cited source for both baselines:
    [CK05], G. Christodoulou and E. Koutsoupias, *The price of anarchy of
    finite congestion games*, STOC 2005, pp. 67–73. I read the proceedings
    text in full. I also read the 11-page authors' version that the JSON
    links (https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf), fetched
    in this run, for its theorem numbers. https://doi.org/10.1145/1060590.1060600
    resolves to the ACM Digital Library page.
    *   Lower: Theorem 6 of the proceedings (Theorem 5 of the authors'
        version) proves Ω(√N). Its proof takes `N = k² − k + 1`, latencies
        `f(k) = k`, `Max(A) = k²` and `Max(P) = k`, "so the price of anarchy
        is k = √N + O(1)". Along that sequence the constant is `≥ 1`.
    *   Upper: Theorem 5 of the proceedings (Theorem 4 of the authors'
        version) proves O(√N). The last line of its proof is
        `c₁(A) ≤ (1 + √(5N/2)) Max(P)`, so the constant is `≤ √(5/2)`. The
        proof is written for `f_e(k) = k`. I checked that it carries over to
        the Setup's affine latencies `a_e k + b_e`, `a_e, b_e ≥ 0`, with the
        same `N`. The bound is `c₁(A) ≤ Σ_{P₁} a_e n_e(A) + c₁(P)`, and
        Cauchy–Schwarz gives
        `(Σ_{P₁} a_e n_e(A))² ≤ c₁(P) · Sum(A) ≤ c₁(P) · (5/2) N Max(P)`.
        The sealed domain proves this as `maxCost_le_of_isPureNash`
        (`Lemmas/UpperBounds.lean`), and the calibration target
        `Stmt_errorTerm` proves it in the challenge's own terms.
3.  Then I read the four files and checked them against my notes (below).
4.  `lake build LoopGT.Domains.AffineCongestion.Challenges.MaxCostSqrtConstant`
    and `lake build
    LoopGT.Domains.AffineCongestion.Challenges.MaxCostSqrtConstant.Calibration`:
    both succeeded (exit 0, with no `sorry` and no warnings).
    `python -m loopgt freeze check`: frozen files OK.

## The statement

`scaledMaxExceeds g G r := maxExceeds G (r · √n + g n)`, where `n` is the
number of players of `G` and the square root is `Real.sqrt`.

*   `lower c` is `∃ g, IsLittleOSqrt g ∧ ∀ N ≥ 1,
    RaisesLowerBoundInLimit family (numPlayers = N) (scaledMaxExceeds g) c 1`.
    It unfolds to: `c > 1`, and with one `g = o(√N)`, for every `N ≥ 1` and
    every `b < c`, some valid game with exactly `N` players has a pure Nash
    equilibrium `A` and a profile `P` with `Max(A) > (b√N + g N) Max(P)`.
    This is `PoA(N) ≥ c√N + g(N)` for every `N ≥ 1`. It is equivalent to
    `liminf PoA(N)/√N ≥ c`:
    *   take `g(N) = min(0, PoA(N) − c√N)`;
    *   `PoA(N)` is finite by Theorem 5;
    *   a negative threshold is exceeded by any valid game with `Max(A) > 0`,
        and such games exist for every `N ≥ 1`, so negative values of `g`
        do no harm.
*   `upper c` is `∃ g, IsLittleOSqrt g ∧ LowersUpperBound family True
    (scaledMaxExceeds g) c √(5/2)`. It unfolds to: `c < √(5/2)`, and no valid
    game exceeds `c√n + g n`. This is equivalent to
    `limsup PoA(N)/√N ≤ c`, with the same construction of `g`.
*   Degenerate games. A valid game with `Max(P) = 0` has every facility of
    every `P_i` at cost 0 under any load. Every Nash equilibrium of such a
    game then costs 0, so `maxExceeds` never holds there (`0 < t · 0` is
    false), and no such game makes either side trivial.
*   `maxExceeds G t` gets weaker as `t` decreases on valid games, because
    costs are nonnegative. So `scaledMaxExceeds g G r` gets weaker as `r`
    decreases (`√n ≥ 0`). The two `monotone` targets prove this.
*   Neither side can be won trivially:
    *   `Stmt_upperFloor` excludes every `upper c` with `c < 1`;
    *   `Stmt_lowerCeiling` excludes every `lower c` with `c > √(5/2)`;
    *   the condition of `lower` excludes no `N ≥ 1` (padding);
    *   the condition of `upper` is `True` over the valid games.
*   The predicates (`RaisesLowerBoundInLimit` for `lower`, `LowersUpperBound`
    for `upper`) and the type `Rat` match the JSON file.
*   Imports. The challenge imports only the Setup, which brings the Core.
    `Calibration.lean` imports only the challenge.
*   There is no certificate.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| lower, `RaisesLowerBoundInLimit`, `Rat` | `lowerBaseline = 1` | [CK05] Theorem 6 (authors' version, Theorem 5): ratio `k` at `N = k² − k + 1`, `f(k) = k` (valid in the Setup), "`k = √N + O(1)`", so `c ≥ 1` along that sequence. Every `N` follows by padding with players alone on a facility of latency 0, which the source does not write. `Stmt_lowerBaselineHolds` proves the baseline in the challenge's exact form. | right |
| upper, `LowersUpperBound`, `Rat` | `upperBaseline = √(5/2)` | [CK05] Theorem 5 (authors' version, Theorem 4), last line of the proof: `c₁(A) ≤ (1 + √(5N/2)) Max(P)`, so `c ≤ √(5/2)`. It holds for affine latencies with the same `N` (above), and `Stmt_errorTerm` proves it with `g = 1`. | right |

Both JSON citations name the right theorem in both numberings, and both
links open. The docstrings of `lowerBaseline` and `upperBaseline` state the
source's claims correctly, including the printed `⌈(i−1)/k⌉`, which has to
be read as `⌈(i−1)/(k−1)⌉`.

## Definitions and statements

| Definition / statement | Source reference | Verdict | Note |
|---|---|---|---|
| `lowerBaseline` | [CK05] Thm 6 and proof | right | `1`; see the table above |
| `upperBaseline` | [CK05] Thm 5, last line of proof | right | `√(5/2)` |
| `scaledMaxExceeds` | [CK05] §2, `Max(A)` and PoA as `sup_A`; the question's `(c + o(1))√N` | right | uses the real `√` of the number of players and the Setup's `maxExceeds` (some NE, some profile) |
| `IsLittleOSqrt` | the question, `o(1)` | right | `g N / √N → 0` along `ℕ` |
| `lower` | the question, the lower bound on `c` | right | equivalent to `liminf PoA(N)/√N ≥ c`, `c > 1` |
| `upper` | the question, the upper bound on `c` | right | equivalent to `limsup PoA(N)/√N ≤ c`, `c < √(5/2)` |
| `Stmt_lowerMonotone` (`monotone`, lower) | Core, worst-case predicates | right | for every `g`, on valid games |
| `Stmt_upperMonotone` (`monotone`, upper) | Core | right | same relation as the lower side; one target per side, as required |
| `Stmt_upperFloor` (`floor`, upper) | [CK05] Thm 6 family | right | `∀ c < 1, ¬ upper c`. It is strict because no single instance can do better against `o(√N)`, and `upper 1` is open. A floor at any `c₀ < 1` follows. |
| `Stmt_lowerCeiling` (`ceiling`, lower) | [CK05] Thm 5 | right | `∀ c > √(5/2), ¬ lower c` |
| `Stmt_lowerBaselineHolds` (`baseline`, lower) | [CK05] Thm 6 plus padding | right | `ExceedsInLimit` at `1` for every `N ≥ 1`, with one `g`; the padding is stated in its `source` |
| `Stmt_knownCK05K2` (`known`) | [CK05] Thm 6 at `k = 2` | right | I checked by hand that `G₂` has ratio exactly 2: all four profiles are equilibria, with `Max` 2, 3, 3 and 4, and `min Max(P) = 2` |
| `Stmt_singleInstance` (`distinguish`, misreading 1) | the question | right | `G₂` exceeds `(11/10)√3`; and `lower c` is, for every `c` and `N₀ ≥ 1`, exactly the tail form over all valid games with `N ≥ N₀` players |
| `Stmt_errorTerm` (`distinguish`, misreading 2) | [CK05] Thm 5; the question | right | `G₂` exceeds `1·√3` but not `1·√3 + 1`; the baseline holds with `g = 1`, with a `Witness` conjunct |
| `Stmt_fixedN` (`distinguish`, misreading 3) | the question | right | `upper c` is, for every `c` and `N₀`, exactly the tail form over all valid games with `n ≥ N₀` players |
| `Stmt_realSqrt` (`distinguish`, misreading 4) | [CK05] Thms 5, 6, "N is the number of players" | right | `G₂` does not exceed `(6/5)√3` (fails under `Nat.sqrt`, `√2`, `√1`), and exceeds `1·√3` (fails under `√6`) |
| `Stmt_maxNotSum` (`distinguish`, misreading 5) | [CK05] §2, Thm 1 | right | `G₃` exceeds the threshold `5/2`, and no valid game has a sum ratio above `5/2`; under the sum reading the two conjuncts contradict each other |
| `Stmt_allGames` (`distinguish`, misreading 6) | [CK05] §2, "asymmetric" includes all games; Thm 7 | right | see "Misreadings" below |
| `Stmt_someEquilibrium` (`distinguish`, misreading 7) | [CK05] §2, `sup_{A Nash eq.}` | right | `G₂` exceeds the threshold `3/2` through `A`, while its optimum is an equilibrium with ratio `≤ 3/2`; under "every" or "the best" equilibrium the first conjunct is false |
| `Stmt_everyN` (`distinguish`, misreading 8) | the question | right | `lower c →` the bound for every `N ≥ 1`; the converse form is in `Stmt_singleInstance` |

Hypotheses of the targets. Each one can hold, and each bound type is
inhabited:

*   `c < 1` in `Stmt_upperFloor`;
*   `c > √(5/2)` in `Stmt_lowerCeiling`;
*   `r' ≤ r` and a valid `G` in the two `monotone` targets;
*   `N₀ ≥ 1` in `Stmt_singleInstance`.

`Stmt_allGames` (last conjunct) and `Stmt_everyN` assume `upper c` or
`lower c`. That is the form `stmt → …`, which is allowed. No target assumes
the answer on instances other than its own.

## Misreadings

| # | Misreading | Ruled out by | How |
|---|---|---|---|
| 1 | lower side through one instance | `Stmt_singleInstance` | The iff fixes `lower` exactly, for every `c`, as the tail form. Under the misreading, `lower (11/10)` holds by `G₂` (its first conjunct), so the iff would claim the intended lower bound `11/10`, which is open. The audit could not have proved it. No finite fact can tell the two apart, as the list of misreadings itself says; this form target is the right test. |
| 2 | upper side without `o(1)` | `Stmt_errorTerm`, `Stmt_fixedN` | `Stmt_errorTerm`: `G₂` breaks the uniform form at `c = 1` but not the form with `g = 1`, and the baseline holds only with an error term. `Stmt_fixedN` fixes `upper` as `∃ g = o(√N)`. |
| 3 | one fixed `N`, or the ratio without normalisation | `Stmt_fixedN`, `Stmt_singleInstance` | Both sides are unchanged when the games with fewer than `N₀` players are removed, for every `N₀`. |
| 4 | `Nat.sqrt`, or the `√` of the number of facilities or of the strategy size | `Stmt_realSqrt` | Each variant falsifies one of the two conjuncts. |
| 5 | sum social cost | `Stmt_maxNotSum` | Under the misreading the two conjuncts contradict each other. |
| 6 | symmetric games only, or restricted latencies | `Stmt_allGames`, and the classes in `Stmt_fixedN` and `Stmt_singleInstance` | Under the symmetric reading, `upper (1/2)` holds with `g = 5/2`, and the last conjunct would then need a `g = o(√N)` that covers all valid games at `1/2`, which [CK05] Thm 6 refutes. For the restricted latencies, the iff targets quantify over every valid game (`gameConstant`, with `a = 0` and `b = 1`, is valid). |
| 7 | every equilibrium, or the best one | `Stmt_someEquilibrium` | The first conjunct is false under the misreading. |
| 8 | lower side along infinitely many `N` | `Stmt_singleInstance`, `Stmt_everyN` | Lower is fixed as a bound for every large `N` (liminf). The variant "along `N = k² − k + 1` only" is equivalent to the intended side by padding: `PoA` is nondecreasing in `N` and `N_{k+1}/N_k → 1`. So it is not a different statement, and no target needs to tell it apart. |

## Required changes

none

## Suggestions

1.  [wording] The JSON baselines and the docstrings call the 11-page preprint
    at `cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf` (dated November 2004)
    "the authors' full version". That text itself says "We leave the details
    for the full version", so "the authors' version" or "the authors'
    preprint" would be more accurate. The link and the theorem numbers
    (Theorem 4, upper; Theorem 5, lower) are right.
2.  [wording] The lower baseline in the JSON file could say, as the `source`
    of `Stmt_lowerBaselineHolds` already does, that `c ≥ 1` for every `N`
    needs players added alone on a latency-0 facility, a step the source does
    not write.

## Open choices

1.  The challenge asks only for the constant `c`, not for "the exact value as
    a function of `N`". The question allows this ("or at least the constant
    `c`").
2.  The error term `g = o(√N)` has any sign, is chosen by the solution and is
    quantified outside the Core predicate, as `C` is in the domain's
    `Stmt_maxUpperBound`.
3.  The lower side is a liminf (a bound for every `N ≥ 1`), not a limsup. This
    follows from "`(c + o(1))√N`", and the two sides together pin down `c`.
4.  Values are `Rat`, and both sides are strict against the baselines
    (`c > 1`, `c < √(5/2)`). If the constant is irrational, solutions only
    approach it. If it is `1`, `upper 1` settles it and the lower side cannot
    move.
5.  The ratio compares an equilibrium with any profile `P`, not with `opt`.
    The two agree for thresholds `≥ 0`, because the optimum is attained.
6.  The floor is `∀ c < 1, ¬ upper c`, not `≤`, because `upper 1` is open.

## Doubts for a human

none

VERDICT: APPROVE
