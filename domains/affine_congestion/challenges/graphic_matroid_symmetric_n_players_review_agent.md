# Challenge review: `affine_congestion@graphic_matroid_symmetric_n_players`

Reviewer: Setup Reviewer, unattended run
`20261202T145532Z-setup_reviewer-claude-code-191a`.

Unit under review:

*   `domains/affine_congestion/challenges/graphic_matroid_symmetric_n_players.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/GraphicMatroidSymmetricNPlayers.lean`

The Setup (`lean/LoopGT/Domains/AffineCongestion/Setup.lean`) is sealed and
was not reviewed again.

## Procedure

1.  I wrote down what a faithful statement must say before I opened the
    unit (run directory, `notes_question.md`).
2.  The JSON file has `"kind": "conjecture"` and no side, so there is no
    baseline to check. I still read the three sources the Lean file relies
    on, to check the statement and its quotations (run directory,
    `notes_sources.md`):
    *   [FHU24] W. Fokkema, R. Hoeksma and M. Uetz, *Price of anarchy for
        graphic matroid congestion games*, SAGT 2024, LNCS 15156,
        pp. 371-388, https://doi.org/10.1007/978-3-031-71033-9_21. I read
        the open copy at ris.utwente.nl in full. The DOI resolves to the
        Springer chapter.
    *   [HM26] B. Hao and C. Michini, *Price of anarchy in paving matroid
        congestion games*, ACM TEAC 14 (2026),
        https://doi.org/10.1145/3787968. I read the manuscript at
        optimization-online.org: Section 4 for the model and Section 6,
        the conclusion. Crossref confirms the title, the authors, volume 14,
        issue 3 and the year 2026.
    *   [CK05] Theorem 3, from `notes/sources/ck2005.pdf`. It is the sealed
        calibration target `Stmt_symmetricSumUpperBound`, which
        `Proofs.lean` proves without `sorry`.
3.  I read the two files and compared them with my notes (below).
4.  `lake build LoopGT.Domains.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers`:
    the build completed successfully.

## The question and the statement

My notes for the question: the quantity is the pure price of anarchy of
the sum social cost. The instances are, for each fixed `N`, the symmetric
games with exactly `N` players whose facilities are the edges of a graph,
all of them, and whose common strategy set is the set of all spanning trees
of that graph, with affine latencies `a_e k + b_e`, `a_e, b_e ≥ 0`. The
question asks whether the supremum equals `(5N - 2)/(2N + 1)` for every
`N ≥ 5`. The upper half is known from [CK05], Theorem 3, so the open half
is the lower one. [FHU24], Theorem 4, shows that no finite graph attains
the value, so the lower half has to be stated in the limit.

Comparison, definition by definition:

| Definition / statement | Source reference | Verdict | Note |
|---|---|---|---|
| `adjacent ends T x y` | [FHU24], Section 2 (undirected graph `G(V, E)`) | right | An edge of `T` joins `x` and `y` in either orientation. The graph is undirected, as in the source. |
| `IsSpanningTree ends T` | [FHU24], Section 2: "each player must choose a spanning tree in G" | right | It requires `T.card + 1 = m` and that `T` connects every two vertices (`ReflTransGen` of `adjacent ends T`). A connected edge set on `m` vertices has at least `m - 1` edges that are not loops, so `m - 1` edges exclude loops, parallel pairs and cycles. These are exactly the spanning trees. `m = 0` has no tree (`card + 1 = 0` is impossible). `m = 1` has only `∅`. |
| `IsGraphicMatroidGame G` | [FHU24], Section 2: resources are the edges, the same spanning trees for every player ("symmetric if that matroid is the same for all players") | right | `ends` is total on `Fin G.numFacilities`, so every facility is an edge. The `↔` for every `i` makes the strategy set exactly the set of spanning trees, and the same set for every player. Parallel edges are allowed, as [FHU24], Instance 2, needs ("two parallel edges"). |
| `symmetricValue N` | [CK05], Theorem 3; question | right | `(5N - 2)/(2N + 1)` over `ℝ`, with the cast taken before subtraction, so there is no truncation in `ℕ`. |
| `graphicWithPlayers N` | question ("exactly `N` players") | right | `IsGraphicMatroidGame G ∧ G.numPlayers = N`. |
| `stmt`, quantifier | question ("for every `N ≥ 5`") | right | `∀ N, 5 ≤ N → …`. `¬ stmt` is the answer "no for some `N ≥ 5`". |
| `stmt`, `NeverExceeds` part | [CK05], Theorem 3 | right | A graphic matroid game is `IsSymmetric`, so this part follows from the proved `symmetricSumUpperBound`. It cannot be false, so `¬ stmt` must refute the lower part, which is the open question. |
| `stmt`, `ExceedsInLimit` part | question; [FHU24], Theorem 4 and Section 5; [HM26], Section 6 | right | For every `b < (5N - 2)/(2N + 1)`, some valid graphic game with `N` players has `Sum(A) > b · Sum(P)`. That is exactly "supremum ≥ value". It is in the limit, as [FHU24], Theorem 4, requires: an `Exceeds` at the value would be false. At `b = 0` it gives a valid instance of the class, so `NeverExceeds` is not vacuous when `stmt` holds (rule 2). |
| Monotonicity of `sumExceeds` | `lean/LoopGT/Core.lean`, worst-case predicates | right | On valid games `Sum(P) ≥ 0` because `a_e, b_e ≥ 0`, so `r' ≤ r` and `Sum(A) > r · Sum(P)` give `Sum(A) > r' · Sum(P)`. |
| Solution concept | [FHU24], Section 2: pure NE, `c_i(T) ≤ c_i(T'_i, T_{-i})`; social cost `∑ w_e n_e²` | right | The Setup's `IsPureNash` has the weak inequality over every own strategy, and `sumCost` is the sum of the players' costs. |
| Latencies | question and [HM26], Section 4 and 6: affine `a_r x + b_r`, `a_r, b_r ≥ 0` | right | These are the Setup's latencies. [FHU24] has linear costs (`b_e = 0`, `w_e ≥ 0`), a subclass, so its instances are in the class. |
| Imports | `docs/domain_packs.md`, "Challenges" | right | It imports only `LoopGT.Domains.AffineCongestion.Setup`, which brings in Mathlib and the Core. The namespace is `LoopGT.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers`. |
| JSON file | `docs/domain_packs.md`, "Challenges" | right | `question` is the register id. `kind` is `conjecture`, with neither side, which matches a yes-or-no question for every `N ≥ 5`. |

Trivial solutions. I checked whether a solution could satisfy the
definition trivially:

*   The condition does not exclude every instance. [FHU24]'s instances with
    `N ≥ 5` players (Instance 5) are valid graphic games.
*   The quantity is not constant.
*   A game whose optimum costs `0` cannot exceed every `r`. If
    `Sum(P) = 0`, every facility in some `P_i` has `a_e = b_e = 0`, so a
    deviation to `P_i` costs `0`, and the Nash condition forces
    `Sum(A) = 0`.
*   The one-vertex graph (strategy `∅`) is a valid instance that exceeds no
    value `r ≥ 0`. It is harmless.

Docstring quotations. I compared each one with the text I read:

*   [CK05], Theorem 3: verbatim.
*   [FHU24], Section 2 ("each player must choose a spanning tree in G",
    `w_e ∈ ℝ≥0`, weak NE inequality, PoA as the largest `c(NE)/c(OPT)`):
    right.
*   [FHU24], Theorems 3, 4, 5 and 6: verbatim and right. Theorem 3 is in
    the limit `k → ∞` and Theorem 5 in the limit `ℓ → ∞`.
*   [FHU24], the ratio `10N²/(4N² + 6N)` and the list
    "1.428, …, 2.105" for `N = 2, …, 8`: verbatim.
*   [FHU24], the Section 5 sentence: verbatim.
*   [HM26], the Section 6 quotation: verbatim from the manuscript.
*   Arithmetic. `10N²/(4N² + 6N) = 5N/(2N + 3)`. The identity
    `(5N - 2)(2N + 3) - 5N(2N + 1) = 6(N - 1)` holds. The values check:
    `N = 5` gives `25/13 ≈ 1.923` and `N = 8` gives `40/19 ≈ 2.105`.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none (`kind: conjecture`) | `stmt`: `NeverExceeds` and `ExceedsInLimit` at `(5N - 2)/(2N + 1)` for every `N ≥ 5` | The upper half is [CK05], Theorem 3, `(5N - 2)/(2N + 1)` for every symmetric affine game, proved in Lean. The best published lower bound for `N ≥ 5` is `5N/(2N + 3)`, in the limit ([FHU24], proof of Theorem 6). It is not a baseline of the challenge. | right |

## Required changes

none

## Suggestions

1.  The challenge cites [FHU24] and [HM26] only in its docstring.
    `domains/affine_congestion/sources.json` has no record of either. This
    is not part of the unit. A later pull request may add them as source
    records, so that `python -m loopgt status` checks their form.
2.  The module docstring could say in one sentence that a construction
    with linear costs (`b_e = 0`) proves `stmt` for an `N`, while `¬ stmt`
    must rule out affine instances too. A reader comparing with [FHU24],
    which is about linear costs only, then sees the asymmetry at once.

## Open choices

*   **Affine versus linear latencies.** [FHU24] studies linear costs
    `w_e n_e`. The question and [HM26], Section 6, say "affine delay
    functions". The challenge takes the affine class of the Setup, as the
    question says. The two classes have the same upper bound ([CK05],
    Theorem 3, holds for affine costs), and the linear class is contained in
    the affine one. So a "yes" for linear costs gives a "yes" here, while a
    "no" here is a stronger statement than a "no" for linear costs.
*   **Graphs.** The Setup's choice is multigraphs with loops allowed, on the
    vertices `Fin m` for some `m`. [FHU24] needs parallel edges. A loop lies
    in no spanning tree, so it only adds a facility that no strategy uses.
    A disconnected graph has no spanning tree and is excluded by
    `strategies_nonempty`. Its graphic matroid (spanning forests) equals
    that of the connected graph obtained by gluing the components at one
    vertex, so the class would not change if spanning forests were allowed.
*   **One statement for every `N ≥ 5`.** The question asks "for every
    `N ≥ 5`", so `stmt` quantifies over all of them at once. A proof for a
    single `N` (for example `N = 5`) is progress, but it is not a solution
    of this challenge.
*   **Supremum in the limit.** The statement uses `ExceedsInLimit`, not
    `Exceeds`, because [FHU24], Theorem 4, rules out attaining the value.
*   **The `NeverExceeds` half.** It is included so that `stmt` is the
    equality the question asks about. It is already provable from the sealed
    and proved calibration `symmetricSumUpperBound`.

## Doubts for a human

none

VERDICT: APPROVE
