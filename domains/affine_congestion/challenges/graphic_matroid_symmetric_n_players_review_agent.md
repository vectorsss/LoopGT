# Review of the challenge `affine_congestion@graphic_matroid_symmetric_n_players`

Run `20261207T130810Z-setup_reviewer-claude-code-fbe1`, Setup Reviewer, review of the content and
the calibration together.

Unit:

*   `domains/affine_congestion/challenges/graphic_matroid_symmetric_n_players.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/GraphicMatroidSymmetricNPlayers.lean`
*   `domains/affine_congestion/challenges/graphic_matroid_symmetric_n_players/calibration.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/GraphicMatroidSymmetricNPlayers/Calibration.lean`

What I read, in this order:

1.  The question (task and `frontier.md`). I wrote down what a faithful statement must say before
    I opened the Lean file (`runs/<run>/notes_question.md`).
2.  [FHU24] W. Fokkema, R. Hoeksma, M. Uetz, *Price of anarchy for graphic matroid congestion
    games*, SAGT 2024, LNCS 15156, pp. 371-388, https://doi.org/10.1007/978-3-031-71033-9_21, in
    full, from the open copy of the University of Twente repository (18 pages), with page 374
    (Fig. 1) rendered as an image.
3.  [HM26] B. Hao, C. Michini, *Price of anarchy in paving matroid congestion games*, TEAC 14(3)
    (2026), https://doi.org/10.1145/3787968: the journal manuscript on Optimization Online, the
    introduction and Section 6, where the open question is posed.
4.  [CK05] G. Christodoulou, E. Koutsoupias, *The price of anarchy of finite congestion games*,
    STOC 2005, pp. 67-73, https://doi.org/10.1145/1060590.1060600: only the 11-page copy on the
    first author's page, another version. There, Theorem 3 is the *lower* bound for symmetric
    games, and Section 3.2 states the upper bound `(5N - 2)/(2N + 1)` and leaves its proof to the
    full version. I could not read the proceedings version. The domain's sealed calibration
    (`Stmt_symmetricSumUpperBound`, recorded as read in full) numbers the upper bound Theorem 3,
    and the challenge follows it. Lean proves that upper bound
    (`AffineCongestion.Proofs`), so no statement of the challenge depends on this numbering.
5.  The Setup (`Setup.lean`), `Core.lean` and the domain's `Statements.lean`, then the four files
    of the unit and `Calibration/Proof.lean`.

## Sides and baselines

The challenge is a conjecture (`"kind": "conjecture"`), so it has no side and no baseline.

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none (conjecture) | `stmt` | the question; known for `N = 2, 3, 4` ([FHU24], Thms 3, 5), open for `N ≥ 5` ([FHU24], Sec. 5; [HM26], Sec. 6) | right |

Why a conjecture is the right form: the question asks yes or no for every `N ≥ 5`. A proof of
`stmt` answers yes, and a proof of `¬ stmt` answers no. Given the conjuncts that are already known
(below), `¬ stmt` says exactly that, for some `N ≥ 5`, the class does not reach `(5N-2)/(2N+1)` in
the limit.

## Definitions and statements

| Definition / statement | Source | Verdict | Note |
|---|---|---|---|
| `adjacent ends T x y` | [FHU24] Sec. 2: an undirected graph `G(V, E)` | right | An edge of `T` joins `x` and `y` in either direction. Multigraphs and loops are allowed. |
| `IsSpanningTree ends T` | [FHU24] Sec. 2: "each player must choose a spanning tree in G" | right | `T.card + 1 = m` and `T` connects every two vertices. A connected multigraph on `m` vertices with `m - 1` edges is a tree, so a loop or two parallel edges in `T` would leave too few edges to connect the vertices. These are exactly the spanning trees. For `m = 0` no `T` qualifies, so there is no strategy and `Valid` excludes the game. For `m = 1` the only tree is `∅`. I checked by enumeration that the triangle has exactly three trees and the Fig. 1 graph exactly 36. |
| `IsGraphicMatroidGame G` | question; [FHU24] Sec. 2: "symmetric graphic matroid congestion games ... the resources are edges in a graph G(V, E) and each player must choose a spanning tree in G" | right | `∃ m ends, ∀ i T, T ∈ G.strategies i ↔ IsSpanningTree ends T`: one graph, every facility an edge of it, and the strategy set of every player exactly the set of spanning trees. So the game is symmetric. A disconnected graph has no spanning tree and is excluded by `Valid.strategies_nonempty`. |
| `symmetricValue N` | question; [CK05] upper bound for symmetric games; [FHU24] Thm 1 | right | `(5 * (N:ℝ) - 2) / (2 * (N:ℝ) + 1)` in `ℝ`, with the casts before the arithmetic. `Stmt_valueAndRange` checks `23/11` and `38/17`. |
| `graphicWithPlayers N G` | question: "with exactly N players" | right | `IsGraphicMatroidGame G ∧ G.numPlayers = N`. |
| `stmt` | question: "is the pure PoA of the sum social cost equal to (5N-2)/(2N+1) ... for every N ≥ 5"; [FHU24] Sec. 2 (PoA as a supremum of the worst NE over OPT), Thm 4 (no finite graph attains the value) | right | `∀ N ≥ 5, Witness ∧ NeverExceeds ∧ ExceedsInLimit`, each for `graphicWithPlayers N`, `sumExceeds` and `symmetricValue N`. Together the last two say that the supremum equals the value. Reading the value in the limit is forced by [FHU24], Thm 4, and by the supremum in [FHU24], Sec. 2. `Witness` and `NeverExceeds` hold for every `N ≥ 1` (`Stmt_limitNotAttained`, proved from the Setup's `symmetricSumUpperBound`), so `stmt ↔ ∀ N ≥ 5, ExceedsInLimit …`. The quantity is the Setup's `sumExceeds`: worst pure NE, sum social cost, weak Nash inequality, as in [FHU24], Sec. 2. Latencies are the Setup's affine `a_e k + b_e` with `a_e, b_e ≥ 0`, as the question and [HM26], Sec. 6 ("with affine delay functions"), say. [FHU24]'s linear instances are a special case. `sumExceeds` gets weaker as `r` decreases on valid games, since costs are nonnegative. The challenge cannot be satisfied trivially: the class has valid games with positive optimum (`triangleGame N`), the quantity is not constant (`Stmt_worstNashSum`, `Stmt_knownFig1`), and a game whose optimum costs `0` exceeds no `r ≥ 0`. |
| Imports | `docs/domain_packs.md`, "Challenges" | right | The challenge file imports only `LoopGT.Domains.AffineCongestion.Setup`. `Calibration.lean` imports only the challenge. |
| Docstring of the challenge file | [FHU24], [HM26], [CK05] | right | I checked the quotations of [FHU24] (Thms 3, 4, 6, Sec. 5) and [HM26] (Sec. 6) word for word. `10N²/(4N² + 6N) = 5N/(2N + 3)` and `(5N-2)(2N+3) - 5N(2N+1) = 6(N-1)` are correct, and so are the listed values 1.923 to 2.105. I could not check the quotation of [CK05], Theorem 3, against the proceedings text (Suggestion 1). |

## Calibration targets

The challenge is a conjecture, so it needs `witness` and at least one `distinguish` target. It
needs no `floor` or `monotone`. Both kinds are present. The audit given in the task has proved all
eleven targets from the three standard axioms, and here I judge what they say. I checked the
triangle and Fig. 1 claims of the docstrings by my own enumeration of the profiles. Triangle with
two players: optimum `3`, worst NE `4`, best NE `3`. Fig. 1: 36 trees, optimum `8`, worst NE `12`.

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `witness` | witness | `∀ N ≥ 1, Witness family (graphicWithPlayers N)` (the triangle game). It covers every `N ≥ 5` that `stmt` quantifies over. | right |
| `knownFig1` | known | [FHU24], Instance 1 / Fig. 1. The game is valid, graphic with two players, and every `r < 3/2` is exceeded (NE sum 12 against OPT 8, "at least 12/8 = 1.5"). I checked `fig1Ends` against the rendered figure: left vertex `0`; `0–1`, `0–2`; top `1–3`; bottom `2–4`; diagonals `1–4`, `2–3`; two parallel arcs `3–4`. The OPT and NE trees match the colours of the figure. The target tests multigraphs, which [FHU24]'s constructions need. | right |
| `limitNotAttained` | distinguish (misreading 1) | For every `N ≥ 1`: no game of the class exceeds `symmetricValue N` itself, and the class has a game with `NeverExceeds`. So the attained reading is false for every `N`. On its own this speaks of the definitions only, so `notRefutedByUpperBound` ties the point to `stmt`. | right |
| `notRefutedByUpperBound` | distinguish (misreading 1, and the relation in `stmt`) | `¬ stmt → ∃ N ≥ 5, ¬ ExceedsInLimit … sumExceeds (symmetricValue N)`. Under the attained reading, `¬ stmt` follows from [CK05], so a proof of this target would refute the open conjecture. With `valueAndRange` it pins `stmt` between `P 5 ∧ P 6` and `∀ N ≥ 5, P N`. It rules out `stmt := False`, a stronger relation in place of `sumExceeds` (strict or every equilibrium), and a linear restriction written into `stmt`. Its hypothesis is the negation of `stmt`, which the role allows. | right |
| `graphicNotMatroid` | distinguish (misreading 2) | `U(2,4)` (symmetric, a matroid, not graphic) and `{{0,1},{2,3}}` (symmetric, not a matroid) are outside `IsGraphicMatroidGame`, and the triangle game is inside. A widened `IsGraphicMatroidGame` would admit `uniformGame` and fail. | right |
| `exactlySpanningTrees` | distinguish (misreading 3) | The triangle's spanning trees are exactly the three pairs. The connected-spanning-subgraph game is not graphic, which fails the "connected subgraphs" and "contains a tree" readings. `pairGame`, a nonempty proper subset of a multigraph's trees, is not graphic, which fails the "subset of the trees" reading. | right |
| `exactlyNPlayers` | distinguish (misreading 4) | `graphicWithPlayers 5` holds for the triangle game with 5 players and fails for 6 and 4. That fails the "at least", "at most" and "free count" readings. | right |
| `oneGraph` | distinguish (misreading 5) | Each player of `asymmetricGame` has exactly the spanning trees of a graph of its own (`loopEnds0`, `loopEnds1`), yet the game is not graphic. That fails the per-player-graph reading. | right |
| `worstNashSum` | distinguish (misreading 6) | On the triangle game: `sumExceeds T 1` holds and `maxExceeds T 1` fails. An NE has sum equal to the optimum, which fails the "every equilibrium" and price-of-stability relations at `1`, and no strict NE exists. These facts tell the relations apart. That `stmt` uses `sumExceeds` is fixed by `valueAndRange` (`stmt → ExceedsInLimit … sumExceeds`) and `notRefutedByUpperBound`. | right |
| `affineLatencies` | distinguish (misreading 7) | The triangle game, with `intercept 1 = 2 ≠ 0`, is valid and in `graphicWithPlayers 2`, and it exceeds `1`. A linear restriction in `graphicWithPlayers` would fail it. A linear restriction in `stmt` fails `notRefutedByUpperBound`. | right |
| `valueAndRange` | distinguish (misreading 8) | `symmetricValue 5 = 23/11`, `symmetricValue 8 = 38/17` (natural division would give `2`), and `stmt` implies its instances at `N = 5` and `N = 6` separately. That fails "for some `N`" and a range starting after 5. A range starting before 5 adds only true instances (`N = 2, 3, 4`, [FHU24]), and the docstring says so. The text `5 ≤ N` settles it. | right |

Each of the eight misreadings of the task is ruled out by the target that names it. The
hypotheses of the targets can hold: `1 ≤ N`, `stmt` and `¬ stmt` (an open question). Every bound
variable ranges over `ℕ` or `ℝ`. No target assumes the answer on instances other than its own.

## Sources (`graphic_matroid_symmetric_n_players/sources.json`)

| Source | Text read | Record |
|---|---|---|
| [CK05], STOC 2005, pp. 67-73, doi 10.1145/1060590.1060600 | no: only the author's 11-page copy, another version | right. Authors, title, venue, pages, year and DOI match Crossref. `read: "quoted"` is accurate, and the note truthfully describes the author's copy (Theorem 3 there is the lower bound). |
| [FHU24], SAGT 2024, LNCS 15156, pp. 371-388, doi 10.1007/978-3-031-71033-9_21 | yes, in full (open copy, link opened) | right. All fields match the text and Crossref. The note's description of Instance 1 / Fig. 1 is correct. |
| [HM26], TEAC 14(3), pp. 1-25, 2026, doi 10.1145/3787968 | the manuscript (link opened), Section 6 and the introduction | right. Volume, issue and pages match Crossref. The Section 6 quotation matches word for word, and the only other mention of graphic matroids is the introduction's, as the note says. |

`python -m loopgt status`: ledger OK.

## Builds

`lake build LoopGT.Domains.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers
LoopGT.Domains.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers.Calibration
LoopGT.Domains.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers.Calibration.Proof`:
build completed successfully.

## Required changes

none

## Suggestions

1.  The challenge's docstring quotes [CK05], Theorem 3, in quotation marks: "For linear symmetric
    congestion games, the pure price of anarchy of the average social cost is at most
    (5N−2)/(2N+1)". The challenge's own record of [CK05] says that the proceedings text was not
    read, and in the author's copy, the only text available, Theorem 3 is the lower bound. Mark
    the sentence as the domain's statement of the theorem (`Stmt_symmetricSumUpperBound`), not a
    verbatim quotation, or confirm it once a person has the proceedings text.
2.  `Stmt_worstNashSum` tests the Setup's relations. That `stmt` uses `sumExceeds` follows only
    from `valueAndRange` and `notRefutedByUpperBound` together. A sentence in the docstring of
    `Stmt_worstNashSum` saying so would save the next reader the work.

## Open choices

*   **Form of the challenge.** A conjecture over all `N ≥ 5` at once, rather than one bound per
    `N`. The question is a single yes-or-no question for every `N ≥ 5`, so this follows it. `¬ stmt`
    is the answer no.
*   **Equality as a supremum.** `stmt` states `NeverExceeds` and `ExceedsInLimit` at the value,
    not attainment. [FHU24], Sec. 2, defines the PoA of a class as a supremum, and its Thm 4
    rules out attainment. The `NeverExceeds` part, and the `Witness` beside it, are known and make
    `stmt` the stated equality rather than the open half alone.
*   **Graphs.** Multigraphs with loops are allowed, the vertex set is `Fin m` for any `m`, and
    every facility is an edge. [FHU24] uses parallel edges (Instance 2, Fig. 1). A loop is in no
    spanning tree and changes no cost. Disconnected graphs have no spanning tree and are excluded
    by `Valid`.
*   **Spanning trees.** Defined as connected spanning edge sets of size `m - 1`, which is
    equivalent to the usual definition.
*   **Latencies.** The Setup's affine latencies, as the question and [HM26], Sec. 6, state. [FHU24]
    restricts to linear latencies, whose instances are contained.
*   **Degenerate graph with one vertex.** Allowed. Its only strategy is `∅` and its optimum costs
    `0`, so it exceeds no `r ≥ 0` and cannot serve as a solution.

## Doubts for a human

none

## Unverified sources

*   G. Christodoulou and E. Koutsoupias, *The price of anarchy of finite congestion games*, STOC
    2005, pp. 67-73, DOI 10.1145/1060590.1060600. I could not read the proceedings version, only
    the author's 11-page copy. The challenge cites it for the upper bound `(5N - 2)/(2N + 1)` as
    "Theorem 3". Lean proves that bound in the domain (`Stmt_symmetricSumUpperBound`), so only the
    theorem number and the quoted wording are unverified.

VERDICT: APPROVE
