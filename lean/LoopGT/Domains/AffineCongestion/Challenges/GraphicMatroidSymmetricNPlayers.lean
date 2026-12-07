module

public import LoopGT.Domains.AffineCongestion.Setup

/-!
# Challenge `graphic_matroid_symmetric_n_players`

The question: for symmetric games in which the facilities are the edges of a graph and the
strategies of every player are its spanning trees, with exactly `N` players and affine latencies
`f_e(k) = a_e * k + b_e`, `a_e, b_e ≥ 0`, is the pure price of anarchy of the sum social cost,
`PoA_graphic(N)`, equal to `(5N - 2) / (2N + 1)`, the value for all symmetric games, for every
`N ≥ 5`?

Here `PoA_graphic(N)` is the supremum, over the valid games `G` of the Setup with `N` players that
are graphic matroid games (`IsGraphicMatroidGame` below), over the pure Nash equilibria `A` and the
pure strategy profiles `P` of `G`, of `Sum(A) / Sum(P)`, stated through `sumExceeds` of the Setup.

The question is a yes-or-no question for every `N ≥ 5` at once, so the challenge is a conjecture:
a solution proves `stmt`, the answer yes, or `¬ stmt`, the answer no for some `N ≥ 5`.

## Sources

* [CK05] G. Christodoulou and E. Koutsoupias, *The price of anarchy of finite congestion games*,
  STOC 2005, pp. 67-73, https://doi.org/10.1145/1060590.1060600, Theorem 3: "For linear
  symmetric congestion games, the pure price of anarchy of the average social cost is at most
  (5N−2)/(2N+1)", with the latencies `a_e k + b_e`, `a_e, b_e ≥ 0`, of the Setup. It is the sealed
  calibration target `Stmt_symmetricSumUpperBound`. A graphic matroid game is symmetric, so
  `PoA_graphic(N) ≤ (5N - 2) / (2N + 1)` for every `N ≥ 1`.
* [FHU24] W. Fokkema, R. Hoeksma and M. Uetz, *Price of anarchy for graphic matroid congestion
  games*, SAGT 2024, LNCS 15156, pp. 371-388, https://doi.org/10.1007/978-3-031-71033-9_21; the
  open copy https://ris.utwente.nl/ws/files/461199951/978-3-031-71033-9_21.pdf was read in full.
  Its model (Section 2): the resources are the edges of a graph `G(V, E)`, "each player must
  choose a spanning tree in G", the costs are linear, `w_e · n_e` with `w_e ≥ 0`, the social cost
  is `∑_e w_e n_e²`, the sum of the players' costs, and the price of anarchy is the largest
  `c(NE) / c(OPT)` over the pure Nash equilibria. Its results:
  * Theorem 3: for `N = 2` the price of anarchy "equals (5N − 2)/(2N + 1) = 1.6";
  * Theorem 5: for `N = 3` it equals `13/7` and for `N = 4` it equals `2`, both
    `(5N - 2) / (2N + 1)`;
  * Theorem 4: "There exists no finite graph for which a linear congestion game with N players has
    a price of anarchy that matches the value (5N − 2)/(2N + 1)." The values of Theorems 3 and 5
    are reached in the limit (`k → ∞` and `ℓ → ∞` in their proofs), not attained;
  * Theorem 6: "The price of anarchy for linear graphic matroid congestion games equals 5/2 when
    the number of players N is unconstrained." Its proof builds, for every `N ≥ 2`, instances with
    `c(NE) / c(OPT) → 10N² / (4N² + 6N) = 5N / (2N + 3)`, and adds: "for N = 2, 3, 4, 5, 6, 7, 8
    players, Instance 5 also gives the lower bounds 1.428, 1.667, 1.818, 1.923, 2, 2.058, and
    2.105." For `N ≥ 5` this is the best published lower bound found; it is below
    `(5N - 2) / (2N + 1)` for every `N ≥ 2`, since
    `(5N - 2)(2N + 3) - 5N(2N + 1) = 6(N - 1)`, and equal to it at `N = 1`;
  * Section 5 names the open case: "One may wonder how to generalize this idea to obtain tight
    lower bound constructions for each finite numbers of players N ≥ 5."
* [HM26] B. Hao and C. Michini, *Price of anarchy in paving matroid congestion games*, ACM
  Transactions on Economics and Computation 14 (2026), https://doi.org/10.1145/3787968, Section 6
  (read in the manuscript submitted to the journal,
  https://optimization-online.org/wp-content/uploads/2023/11/TEAC_Matroid.pdf): "For graphic
  matroids and N = 2, 3, 4 or infinity with affine delay functions, the PoA can be as large as the
  worst-case PoA of symmetric congestion games [FHU24], which is equal to (5N−2)/(2N+1) [CK05].
  However, for arbitrary N or different delay functions we don't know whether the worst-case PoA
  of symmetric congestion games can be achieved by symmetric matroid congestion games."

## The model and how it maps to the Setup

* A graph on the vertices `Fin m` is a map `ends` from the facilities `Fin G.numFacilities` to
  pairs of vertices, the two endpoints of each edge. Every facility is an edge, so the facilities
  of the game are all the edges of the graph. The graph is a multigraph: two edges may have the
  same endpoints, as in the fence of [FHU24], Instance 2, which "ends on the right with two
  parallel edges". It is undirected: an edge joins its endpoints both ways (`adjacent`). An edge
  may be a loop; a loop is in no spanning tree, so it is a facility that no strategy uses and
  changes no cost.
* `IsSpanningTree ends T`: the edges `T` connect every two vertices and number one less than the
  vertices. A connected graph on `m` vertices has at least `m - 1` edges, and exactly `m - 1` only
  if it has no cycle, since removing an edge of a cycle leaves it connected; so these are the
  spanning trees, the bases of the graphic matroid of a connected graph. A loop or two parallel
  edges in `T` would be a cycle, so `T` has neither.
* `IsGraphicMatroidGame G`: some graph on the facilities has the spanning trees as the strategies
  of every player, so the game is symmetric. `Valid` requires a player and a strategy, so the
  graph of a valid game is connected and has at least one vertex. A graph with one vertex has the
  one spanning tree `∅`, every profile costs `0`, and the game exceeds no value; it is a game of
  the class that no solution can use.
* The latencies are the Setup's affine `a_e k + b_e` with `a_e, b_e ≥ 0`, as the question and
  [HM26], Section 6, say. [FHU24] has linear latencies, `b_e = 0`, a special case, so its
  instances are games of this class. The upper bound of [CK05], Theorem 3, holds for affine
  latencies.
* A pure Nash equilibrium is a profile at which no player lowers its cost by a unilateral switch
  to another spanning tree, with a weak inequality ([FHU24], Section 2, `c_i(T) ≤ c_i(T'_i, T_{-i})`),
  the Setup's `IsPureNash`. The social cost is the sum of the players' costs, the Setup's
  `sumCost`.

## The statement

`stmt` says, for every `N ≥ 5`, that `PoA_graphic(N) = (5N - 2) / (2N + 1)`, in two parts,
beside the conjunct `Witness`, a valid graphic matroid game with `N` players:

* `NeverExceeds`: no valid graphic matroid game with `N` players has a value above
  `(5N - 2) / (2N + 1)`, that is `PoA_graphic(N) ≤ (5N - 2) / (2N + 1)`. It follows from
  [CK05], Theorem 3, and is part of the statement so that `stmt` is the equality that the question
  asks about;
* `ExceedsInLimit`: every value below `(5N - 2) / (2N + 1)` is exceeded by a valid graphic matroid
  game with `N` players, that is `PoA_graphic(N) ≥ (5N - 2) / (2N + 1)`. The supremum is stated
  in the limit because [FHU24], Theorem 4, rules out a game that attains it. This part is the open
  one.

The conjunct `Witness family (graphicWithPlayers N)`, for the same `N`, says that the class has a
valid game, so that the `NeverExceeds` part is not vacuous (`AGENTS.md`, rule 2). It adds nothing
to the two parts, since the `ExceedsInLimit` part, at the value `0`, gives such a game too, but
the audit asks for it beside the `NeverExceeds`, under the same `∀ N`, both in a solution that
proves `stmt` and in a calibration target where `stmt` stands at a positive place, such as
`¬ stmt → …`. Given [CK05], Theorem 3, `¬ stmt`
says that for some `N ≥ 5` some value below `(5N - 2) / (2N + 1)` is an upper bound on
`PoA_graphic(N)`.

Why the worst-case relation is meaningful (`LoopGT.Core`): `sumExceeds G r` gets weaker as `r`
decreases on valid games, since `Sum(P) ≥ 0` there (`a_e, b_e ≥ 0`), so `r' ≤ r` gives
`r' * Sum(P) ≤ r * Sum(P)`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers

/-- In the edge set `T` of the graph `ends`, the vertices `x` and `y` are joined by an edge of
`T`, in either direction: the graph is undirected. -/
def adjacent {m k : ℕ} (ends : Fin k → Fin m × Fin m) (T : Finset (Fin k)) (x y : Fin m) :
    Prop :=
  ∃ e ∈ T, ends e = (x, y) ∨ ends e = (y, x)

/-- `T` is a spanning tree of the (multi)graph on the vertices `Fin m` whose edge `e` has the
endpoints `ends e`: the edges of `T` connect every two vertices, and `T` has `m - 1` edges. A
connected subgraph on `m` vertices with `m - 1` edges has no cycle, so these are exactly the
spanning trees of [FHU24], Section 2. -/
def IsSpanningTree {m k : ℕ} (ends : Fin k → Fin m × Fin m) (T : Finset (Fin k)) : Prop :=
  T.card + 1 = m ∧ ∀ x y : Fin m, Relation.ReflTransGen (adjacent ends T) x y

/-- `G` is a symmetric graphic matroid congestion game ([FHU24], Section 2): its facilities are the
edges of a graph on some vertices `Fin m`, all of them, and the strategies of every player are the
spanning trees of the graph. -/
def IsGraphicMatroidGame (G : Game) : Prop :=
  ∃ (m : ℕ) (ends : Fin G.numFacilities → Fin m × Fin m),
    ∀ i T, T ∈ G.strategies i ↔ IsSpanningTree ends T

/-- The value of the question, `(5N - 2) / (2N + 1)`: the pure price of anarchy of the sum social
cost of symmetric congestion games with `N` players, [CK05], Theorem 3 (upper bound) and
Theorem 4 (lower bound). -/
def symmetricValue (N : ℕ) : ℝ :=
  (5 * (N : ℝ) - 2) / (2 * (N : ℝ) + 1)

/-- The valid games of the class with `N` players: graphic matroid games with exactly `N`
players. -/
def graphicWithPlayers (N : ℕ) (G : Game) : Prop :=
  IsGraphicMatroidGame G ∧ G.numPlayers = N

/-- The conjecture: for every number of players `N ≥ 5`, the pure price of anarchy of the sum
social cost of symmetric graphic matroid congestion games with `N` players and affine latencies is
`(5N - 2) / (2N + 1)`. Some valid such game exists (so that the upper bound is not vacuous), no
valid such game, pure Nash equilibrium `A` and profile `P` have
`Sum(A) > (5N - 2) / (2N + 1) * Sum(P)` (the upper bound of [CK05], Theorem 3), and for every
`b < (5N - 2) / (2N + 1)` some valid such game has a pure Nash equilibrium `A` and a profile `P`
with `Sum(A) > b * Sum(P)` (open for `N ≥ 5`: [FHU24], Section 5; [HM26], Section 6). -/
def stmt : Prop :=
  ∀ N : ℕ, 5 ≤ N →
    LoopGT.Witness family (graphicWithPlayers N) ∧
      LoopGT.NeverExceeds family (graphicWithPlayers N) sumExceeds (symmetricValue N) ∧
      LoopGT.ExceedsInLimit family (graphicWithPlayers N) sumExceeds (symmetricValue N)

end LoopGT.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers
