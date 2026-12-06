# Review of the challenge `affine_congestion@sequential_poa_n_players`

Reviewer: Setup Reviewer, run `20261206T165328Z-setup_reviewer-claude-code-fc0e`
(fresh context, independent of the Modeler). Kind of review: content, with
the calibration.

Unit under review:

*   `domains/affine_congestion/challenges/sequential_poa_n_players.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/SequentialPoaNPlayers.lean`
*   `domains/affine_congestion/challenges/sequential_poa_n_players/calibration.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/SequentialPoaNPlayers/Calibration.lean`

The sealed Setup (`Setup.lean`) was not reviewed again. I read it only for
the definitions the challenge uses.

## What I read, and in which order

1.  The question (Q12, quoted in the task and in `frontier.md`). I wrote
    down what a faithful statement must say before I opened any file of the
    unit (run directory, `notes/01_question.md`).
2.  The source that both baselines cite: J. Correa, J. de Jong, B. de Keijzer
    and M. Uetz, *The inefficiency of Nash and subgame perfect equilibria for
    network routing*, MOR 44(4), 2019, in the authors' version
    (https://wwwhome.ewi.utwente.nl/~uetzm/Preprints/sequentiality-journal-final.pdf).
    I read Section 1, Section 3 (the model, the sequential game, SPE,
    equation (2)), Section 6 (Theorem 5, the start of 6.1 to 6.3,
    Corollary 1 and the paragraph after it) and Section 7. Next I read the
    JSON file, and then my notes on the baselines
    (`notes/02_baselines.md`), all before I opened the Lean file.
3.  For the `known` target: J. de Jong and M. Uetz, *The sequential price of
    anarchy for affine congestion games with few players*, ORL 47(2), 2019,
    in the authors' version (https://wwwhome.ewi.utwente.nl/~uetzm/Preprints/JU2018-2.pdf).
    I read the abstract, Section 3 (the model, "all possible permutations of
    the players"), Theorem 1, Example 2 and the statement of Theorem 8.
4.  Then the four files of the unit, `lean/LoopGT/Core.lean` (`Exceeds`,
    `ExceedsInLimit`, `NeverExceeds`, `RaisesLowerBoundInLimit`,
    `LowersUpperBound`) and the definitions of `Setup.lean` that the unit
    uses.
5.  An exhaustive enumeration, which I wrote myself, of the SPE outcomes, the
    strict-inequality SPEs and the pure Nash equilibria of the eight
    two-player instances of the calibration (`notes/enum.py`, with its output
    in this review, "Calibration targets").

## The question, and what a faithful statement must say

The quantity is `W(N)`, the supremum over valid games `G` with exactly `N`
players, orders of the players and SPE outcomes `A` of `Sum(A) / Sum(OPT)`.
Here `OPT` minimises the sum social cost over pure profiles. The sequential
game is the one of [CJKU19], Section 3: players move in a predefined order,
each sees its predecessors' actions, and a strategy is a full contingency plan
from every history of predecessors' actions to one of the player's own
actions. An SPE asks that at every history, on or off the path, the player
cannot *decrease* its cost by switching (a weak inequality), with the
successors playing their strategies. The answer is a function of `N`. A
better lower bound means a growth that the source does not prove, beyond
`√N`. A better upper bound means anything below the trivial `N`.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| `lower`, `RaisesLowerBoundInLimit`, `Rat` | `lowerBaseline = 1/2`, the exponent of `W(N)`; `lower c` is `c > 1/2` and, for some `g = o(log N)` and infinitely many `N`, `W(N) ≥ N^c e^{g(N)}` | [CJKU19], Section 6, paragraph after Corollary 1: `Γ_x` with `x ≥ 4` a square and `p = x√x` has `n = 6x²` players and `SPoA ≥ x/8 = √n/(8√6)`. This holds for infinitely many `n` (`n = 6k⁴`, `k ≥ 2`), for symmetric network routing games with linear latencies, a subclass of the Setup's games. Exponent `1/2`, with the constant error `g = −log(8√6)`. | right |
| `upper`, `LowersUpperBound`, `Rat` | `upperBaseline = 1`; `upper c` is `c < 1` and, for some `g = o(log N)`, every valid game with `n` players has `Sum(A) ≤ n^c e^{g(n)} Sum(P)` for every SPE outcome `A` and profile `P` | [CJKU19], Section 6: "trivially upper bounded by the number of players, n" for nonnegative affine costs; also Section 1. I re-derived it: at its on-path history, player `i` can switch to `P_i`, where every facility has load at most `n`, so `c_i(A) ≤ Σ_{e∈P_i}(a_e n + b_e) ≤ n c_i(P)`. Exponent `1`, with `g = 0`. | right |

`lower c` is equivalent to `limsup log W(N) / log N ≥ c`. One direction
divides by `log N`. For the other, when the limsup is exactly `c`, take
`g(N) = min(0, log W(N) − c log N)` along a subsequence that attains it, and
`0` elsewhere. Likewise, `upper c` is equivalent to the limsup being at most
`c`. So the two sides state the polynomial exponent of the question's
function. The JSON file names the same predicates and types as the Lean file.
Neither side takes a certificate.

Trivial satisfaction:

*   A game whose optimum costs `0` cannot give an infinite ratio. Every
    facility of `P_i` then has `a_e = b_e = 0`, so each player's switch to
    `P_i` costs `0`, and every SPE outcome costs `0`. With the
    cross-multiplied comparison, such a game exceeds no `r ≥ 0`.
*   A game with no SPE cannot make `upper` vacuous. Every valid game has one,
    by backward induction (the `Σ_i` are finite and nonempty). The
    calibration also shows SPE outcomes for every `N` (`upperFloor`).
*   `g` must be `o(log N)` along all `N`, including the infinitely many `N` of
    `lower`, so `e^{g}` cannot absorb a polynomial factor.
*   `scaledSeqExceeds g G r` gets weaker as `r` decreases on valid games: a
    valid game has `n ≥ 1`, so `n^r` is nondecreasing in `r`, and
    `Sum(P) ≥ 0`. Both monotone targets prove this.

## Definitions and statements

| Definition | Source reference | Verdict | Note |
|---|---|---|---|
| `SeqStrategy`, `IsSeqStrategy` | [CJKU19], Sec. 3: "A strategy `S_i` then specifies for player i the full contingency plan of actions she would choose for each potential choice of actions `A<i`" | right | Depends only on entries `j < i`. At every history of the predecessors' strategies, `S i h ∈ Σ_i`. Values at non-histories are never read. |
| `IsHistory` | Sec. 3, "any choice of actions `A<i` of players 1, …, i − 1" (actions are the player's own options) | right | Requires `h j ∈ Σ_j` for `j < k` only. |
| `playFrom`, `outcome` | Sec. 3: "the outcome resulting from S is then the set of actions chosen by the players when they play according to S" | right | Folds over players `j ≥ k` in increasing order. `S j` reads the entries `< j`, which are already set. The outcome starts from the root, `k = 0`. |
| `IsSPE` | Sec. 3: "for all i and for any choice of actions `A<i` …, player i cannot decrease her cost by switching to an action different from `S_i(A<i)`, … and players i + 1, …, n play strategies `(S_{i+1}, …, S_n)`" | right | Weak inequality, at every history (on or off the path), deviations `T ∈ Σ_i`, and successors restart from stage `i + 1`. |
| `IsSPEOutcome` | Sec. 3, eq. (2), `SPE(I)` | right | |
| `seqSumExceeds` | eq. (2), `max_{SPE} C(SPE)/C(OPT)`, with `OPT` "an outcome minimizing `C(·)`" | right | Same pattern as the Setup's `sumExceeds`. `P` ranges over pure profiles. |
| order `0, …, N − 1` | Sec. 3, "arbitrary predefined order"; Sec. 1, the worst case "taken over all possible orders"; [JU19], Sec. 3 | right | Relabelling the players of a valid game gives a valid game, so the worst case over games and orders is the worst case over games in the fixed order. |
| `scaledSeqExceeds`, `IsLittleOLog` | none (the exponent form) | right | An open choice, declared in the module docstring. See "Open choices". |
| `HasPlayers` | the question, "over games with N players" | right | Exactly `N` players. |
| `lowerBaseline`, `lower` | Sec. 6, paragraph after Corollary 1 | right | See "Sides and baselines". |
| `upperBaseline`, `upper` | Sec. 6, the trivial bound `n` | right | See "Sides and baselines". |
| imports | | right | The challenge imports only `Setup` (which imports `Mathlib` and `Core`). `Calibration.lean` imports only the challenge. |

## Calibration targets

Every fact below was re-derived by my own enumeration of all strategy
profiles of the sequential game (`notes/enum.py`). For each instance, the
SPE outcomes and their costs are:

| Instance | Opt | SPE outcomes (cost) | Pure NE (cost) | SPEs with strict inequality |
|---|---|---|---|---|
| A | 2 | `({0},{1})` 2 | `({2},{0})` 3, `({0},{1})` 2 | none |
| A' | 2 | `({0},{2})` 3, `({1},{0})` 2 | same | none |
| B | 1 | `({0},{1})` 1 | same | 1 |
| C | 5 | `({1},{2})` 5 | same | 1 |
| D | 3 | `({0},{1})` 3, `({1},{0})` 3, `({1},{1})` 4 | same | none |
| E | 7 | `({0,1},{0,2})` 7, `({0,1},{1,2})` 8, `({1,2},{0,2})` 9 | the first two | none |
| F | 3 | `({0},{1})` 3; with player 1 allowed `{0}` off `Σ_1`, also `({2},{1})` 4 | `({0},{1})` | 1 |
| JU | 2 | `({0},{1})` 2, `({1},{2})` 3 | same | none |

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `lowerMonotone` | monotone (lower) | `scaledSeqExceeds g` gets weaker as `r` decreases on valid games, for every `g`. It is the side's `exceeds`. | right |
| `upperMonotone` | monotone (upper) | The same, for the same relation. | right |
| `upperFloor` | floor (upper) | `∀ c < 0, ¬ upper c`, through `privateLinks N` (ratio `1 = N^0` for every `N`, by an SPE that exists). The bound is strict at `0`, because `N^0 e^{g}` with `g = o(log N)` can exceed `1`. To exclude `0` would take a construction of polynomial growth, such as `Γ_x`. The statement implies `∀ c ≤ c₀, ¬ upper c` for every `c₀ < 0`, so the side is not empty. Its `source` says honestly that the instance is not in the paper and follows from the definition. | right |
| `lowerCeiling` | ceiling (lower) | `∀ c > 1, ¬ lower c`: the trivial bound `n` of Sec. 6. | right |
| `knownTwoPlayers` | known | [JU19], Example 2 (weights 1, 1, 2; player 1 on resource 1 or 2, player 2 on resource 2 or 3; optimum 2, worst SPE 3), the tight instance of Theorem 1: valid, 2 players, exceeds every `r < 3/2`, not `3/2`. Matches the text I read. | right |
| `nashNotSequential` | distinguish, misreading 1 | `sumExceeds A 1 ∧ ¬ seqSumExceeds A 1`. Under the Nash reading the second conjunct fails. | right |
| `notNashOutcome` | distinguish, misreading 1 (Nash ∧ SPE) | In E, the SPE outcome of cost 9 is not a pure NE, and `seqSumExceeds E (8/7)` holds. The outcomes that are both NE and SPE cost at most `8 = (8/7)·7`, so the misreading fails the last conjunct. | right |
| `subgamePerfect` | distinguish, misreading 2a | `¬ seqSumExceeds B 1`. The non-credible threat "`{0}` after `{0}`" would make `({2},{1})`, of cost 2, an outcome. | right |
| `offPathActions` | distinguish, misreading 2b | In F, no SPE outcome exceeds `1`. If an action outside `Σ_1` were allowed off the path, `({2},{1})`, of cost 4, would be an outcome. | right |
| `anticipation` | distinguish, misreading 3 | In C, the optimum `({1},{2})` is an SPE outcome and nothing exceeds `1`. Greedy play gives `({2},{2})`, of cost 8, so under the greedy reading both conjuncts fail. The open-loop half of misreading 3 (one action instead of a plan, still required at every history) is not separated by C, since its unique SPE has a constant reply. It is ruled out by `notNashOutcome` and `orderOfMoves`: in E, `({1,2},{0,2})` and in A', `({0},{2})` need a reply of player 1 that depends on player 0's action, and with constant replies neither is an outcome (A' then has only `({1},{0})`). | right (see Suggestion 1) |
| `worstEquilibrium` | distinguish, misreading 4 | In D, some SPE outcome exceeds `1`, while the optimum is also an SPE outcome. "Every SPE", "best SPE" and any single tie-broken SPE fail the conjunction. | right |
| `weakInequality` | distinguish, misreading 5 | `({1},{1})` in D and `({0},{1})` in A are SPE outcomes. With a strict inequality neither game has an SPE. | right |
| `profileOptimum` | distinguish, misreading 6 | `seqSumExceeds G1 r ↔ r < 1`. With `P` ranging over all assignments, `P = (∅)` makes it hold for every `r`. Real division would differ from the cross-multiplied form only at `r < 0` on games whose optimum is `0`, where every SPE outcome also costs `0`. That never matters for the thresholds `N^r e^{g} > 0` of the challenge, so that variant cannot change the challenge. | right |
| `orderOfMoves` | distinguish, misreading 7 | A does not exceed `1`; A' exceeds `1` but not `3/2`. A reversed order swaps these facts, and the best order per game makes A' fail. Strategies read only the predecessors. | right |
| `familyOfGames` | distinguish, misreading 8 | `HasPlayers 1` admits no exceeding game (fails with no player count). A' is in `HasPlayers 2`, with 3 facilities, not symmetric and not linear (fails with facilities counted, or with symmetric or linear games only). `G1 ∉ HasPlayers 2` (fails with "at most N"). `¬ seqSumExceeds G1 2` (fails with the comparison reversed). | right |

Every misreading of the task is ruled out by a `distinguish` target. Misreading
3 is ruled out by `anticipation` (myopic play) together with `notNashOutcome`
and `orderOfMoves` (open-loop play). Each hypothesis of a target can hold:
`family.valid` games exist, the only side hypothesis is `0 ≤ g 1` in
`familyOfGames`, every bound type is inhabited, and no target assumes the
answer on other instances. The kinds the docs require are all present:
`monotone` on both sides, `floor` on `upper`, at least one `distinguish`. A
`known` and a `ceiling` are also present.

## Builds and checks

*   `lake build LoopGT.Domains.AffineCongestion.Challenges.SequentialPoaNPlayers
    LoopGT.Domains.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration
    LoopGT.Domains.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Proof`:
    "Build completed successfully".
*   `python -m loopgt selftest affine_congestion`: "checkers pass their
    fixtures".
*   `Calibration/Proof.lean` has no `sorry`, `axiom` or `native_decide`. The
    audit quoted in the task proves all 15 targets from the three standard
    axioms.
*   Links: `https://doi.org/10.1287/moor.2018.0968` resolves to INFORMS, and
    `https://doi.org/10.1016/j.orl.2019.01.008` resolves to Elsevier. The
    authors' address `wwwhome.ewi.utwente.nl/~uetzm/...` answers with a 301
    to `marcuetz.personalweb.utwente.nl/...` and serves the PDF I read.

## Required changes

none

## Suggestions

1.  The `note` of `anticipation` names the open-loop reading too, but its
    fact separates only the myopic one. It could say that `notNashOutcome`
    and `orderOfMoves` rule out the open-loop half. Alternatively, it could
    add the conjunct `IsSPEOutcome gameASwapped ![{0}, {2}]`, whose SPE needs
    a reply that depends on player 0's action.
2.  The quote of the open question in the module docstring ("Whether
    instances can be constructed …") differs in wording from the authors'
    version I read ("If instances can be constructed where the sequential
    price of anarchy is asymptotically worse than √n, remains open"). The
    published version may read as quoted. The docstring could say which
    version it quotes.
3.  The authors' links in the JSON file and the docstrings permanently
    redirect (301) to `https://marcuetz.personalweb.utwente.nl/Preprints/…`.
    They could use the new address.
4.  `upperFloor` excludes only negative exponents. A `floor` at a positive
    exponent, or a `baseline` target for `lower` at `1/2` through `Γ_x`,
    would test the definitions against the source's own construction, but it
    would be a long proof. It is optional.

## Open choices

1.  **The polynomial exponent.** The question asks for `W(N)` as a function
    of `N`. A solution carries one rational, so the challenge asks for
    `limsup log W(N) / log N`, with an error `e^{o(log N)}`. A growth such as
    `√N log N` would answer the source's open question ("asymptotically worse
    than √n") but does not solve `lower`. A bound `N / log N` is below the
    trivial bound but does not solve `upper`. The docstring states this
    openly. The exponent is the natural one-number summary: the published
    bounds `√N/(8√6)` and `N` are exactly its baselines `1/2` and `1`.
2.  **Infinitely many `N` on the lower side** (a limsup, not a liminf). This
    matches the source, whose construction exists only for `n = 6k⁴`.
3.  **One fixed order** `0, …, N − 1` in place of the worst case over orders.
    The two are equivalent, because the family is closed under relabelling
    players.
4.  **The class of games.** The question says "games of the Setup": general
    affine congestion games, as in [JU19]. [CJKU19]'s lower bound lives in
    the subclass of symmetric network routing games with linear latencies,
    and its upper bound `n` holds for the whole class.
5.  **Strategies as functions of a whole profile** that read only the
    predecessors' entries, and are unconstrained at assignments that are
    not histories. Play never reaches such assignments, so this choice has
    no effect.
6.  **The supremum, not a maximum.** `lower` is stated with
    `RaisesLowerBoundInLimit`, so `W(N)` need not be attained.

## Doubts for a human

none

VERDICT: APPROVE
