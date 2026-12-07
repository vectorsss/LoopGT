module

public import LoopGT.Domains.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers

/-!
# Calibration of the challenge `graphic_matroid_symmetric_n_players`

The statements that test the definitions of the challenge before it is sealed
(`docs/domain_packs.md`, "Calibration of a challenge"). Each target that
`domains/affine_congestion/challenges/graphic_matroid_symmetric_n_players/calibration.json`
lists names one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only, from the challenge, the Setup, the Core
and libraries.

The challenge is a conjecture, with no side, so it needs a `witness` and `distinguish` targets
and no `monotone` or `floor` target. A fact about the class is stated through the challenge's own
definitions, `IsGraphicMatroidGame`, `graphicWithPlayers`, `symmetricValue` and `stmt`, never by
writing the condition again, so that a change of a definition changes the target too.

## The instances

Latencies are `f_e(k) = a_e k + b_e` with `a_e = slope e`, `b_e = intercept e`. Players,
facilities and vertices are indexed from `0`.

* The triangle: vertices `u = 0`, `v = 1`, `w = 2` and edges `e0 = uv`, `e1 = uw`, `e2 = wv`
  (`triangleEnds`). Its spanning trees are the three pairs of edges, `triangleTrees`; the set of
  all three edges is connected but is not a tree.
* `triangleGame N`: `N` players, the triangle's edges as facilities, the spanning trees as the
  strategies of every player, `f_{e0}(k) = k`, `f_{e1}(k) = 2`, `f_{e2}(k) = 0` (slopes
  `1, 0, 0`, intercepts `0, 2, 0`). For `N = 2` (checked by enumeration of the 9 profiles):
  `A = ({e0,e2}, {e0,e2})` is a pure Nash equilibrium with costs `(2, 2)`, `Sum(A) = 4`; the
  profiles `({e0,e2}, {e1,e2})` and `({e1,e2}, {e0,e2})` are pure Nash equilibria with costs
  `(1, 2)` and `(2, 1)`, `Sum = 3`, the optimum; no other profile is an equilibrium; every
  equilibrium has `Max = 2` and every profile `Max ≥ 2`; no profile is a strict equilibrium,
  since each equilibrium has a deviation of equal cost. So `sumExceeds (triangleGame 2) r` holds
  exactly for `r < 4/3`, and `maxExceeds (triangleGame 2) 1` fails.
* `connectedGame`: two players on the triangle's edges, with the same latencies, whose strategies
  are the connected spanning subgraphs of the triangle, the three trees and `{e0, e1, e2}`.
* `uniformGame`: two players, four facilities, `f_e(k) = k`, and the strategies all six
  `2`-element subsets: the bases of the uniform matroid `U(2,4)`, which is not graphic.
* `pairGame`: two players, four facilities, `f_e(k) = k`, strategies `{{0, 1}, {2, 3}}`. Both are
  spanning trees of the multigraph `pairEnds` on `u = 0`, `v = 1`, `w = 2` with the edges `0` and
  `2` from `u` to `v` and `1` and `3` from `v` to `w`, which has four spanning trees.
* `asymmetricGame`: two players, two facilities, `f_e(k) = k`, player `0` with the strategies
  `{{0}}` and player `1` with `{{1}}`. Each is the set of spanning trees of a graph on two
  vertices with one edge and one loop (`loopEnds0`, `loopEnds1`), a different graph for each
  player.
* `fig1Game`: Instance 1 of [FHU24] (Section 2, Fig. 1): `N = 2` players, all edges of unit cost
  (`f_e(k) = k`), on the graph with five vertices and eight edges `fig1Ends`. Numbering the
  vertices of Fig. 1 left `0`, top left `1`, bottom left `2`, top right `3`, bottom right `4`, the
  edges are `e0 = (0, 1)`, `e1 = (0, 2)`, `e2 = (1, 3)`, `e3 = (2, 4)`, `e4 = (1, 4)`,
  `e5 = (2, 3)` (the two diagonals are `e4` and `e5`) and the two parallel edges
  `e6 = e7 = (3, 4)`. The strategies are all its spanning trees (36 of them). The figure's
  optimum is `({e0, e2, e5, e7}, {e1, e3, e4, e6})` (orange, blue), two edge-disjoint trees of
  cost `4` each, total `8`; its equilibrium is `({e0, e1, e2, e4}, {e0, e1, e3, e5})`, sharing
  `e0` and `e1`, of cost `6` each, total `12`. The source: "the PoA for N = 2 players is at least
  12/8 = 1.5". (Enumeration of the 36 × 36 profiles gives the optimum `8` and the worst
  equilibrium `12`.)

[FHU24] W. Fokkema, R. Hoeksma and M. Uetz, *Price of anarchy for graphic matroid congestion
games*, SAGT 2024, LNCS 15156, pp. 371-388, https://doi.org/10.1007/978-3-031-71033-9_21; open
copy https://ris.utwente.nl/ws/files/461199951/978-3-031-71033-9_21.pdf.

## Misreadings

Each `distinguish` target rules out the misreading that its `note` names, numbered as in the list
of misreadings given for this challenge (1 to 8); every misreading of that list has a target.
Two remarks on what the targets cannot do:

* Misreading 8, a range of `N` other than `N ≥ 5`: `Stmt_valueAndRange` shows that `stmt` implies
  its instances at `N = 5` and `N = 6`, which rules out a range that starts later and the reading
  "for some `N`". A range that starts earlier, `N ≥ 2` say, adds the instances `N = 2, 3, 4`,
  which are true ([FHU24], Theorems 3 and 5), so no true fact about the definitions can show that
  `stmt` does not imply them; the docstring of `stmt` and its `5 ≤ N` are the only check.
* Misreading 1, the value attained: two targets. `Stmt_limitNotAttained` shows that the attained
  form is false for every `N ≥ 1`, from the definitions and [CK05], Theorem 3, and that the
  `NeverExceeds` part of `stmt` holds for every `N ≥ 1`, beside a valid game of the class. It
  speaks of the definitions only, so it would hold as well if `stmt` were written in the attained
  form. `Stmt_notRefutedByUpperBound` ties the point to `stmt` itself: `¬ stmt` gives some
  `N ≥ 5` at which the class does not reach `(5N - 2)/(2N + 1)` in the limit. With `stmt` as it
  is, this follows from the `NeverExceeds` part of `Stmt_limitNotAttained`. Under the attained
  misreading `¬ stmt` follows from [CK05] alone, so the target would be the negation of the open
  conjecture, which nobody can prove. It also completes `Stmt_valueAndRange`, which shows only
  `stmt → ExceedsInLimit …`: a variant of `stmt` that implies the sum limit without being implied
  by it (strict or every-equilibrium relations in place of `sumExceeds`, or a linear restriction
  written into `stmt`) fails this target. In `¬ stmt → …`, `stmt` stands under a `¬` on the left
  of an implication, two flips, so at a positive place, where its holding makes the target true;
  the vacuity check of the audit (`docs/verification.md`) accepts it there because `stmt` states
  `Witness family (graphicWithPlayers N)` beside its `NeverExceeds`, under its own `∀ N`. No
  conjunct outside `stmt` could guard it, since a `Witness` guards only a predicate of the same
  binder.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers.Calibration

open LoopGT.AffineCongestion
open LoopGT.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers

/-- The triangle on the vertices `u = 0`, `v = 1`, `w = 2`: `e0 = uv`, `e1 = uw`, `e2 = wv`. -/
abbrev triangleEnds : Fin 3 → Fin 3 × Fin 3 :=
  ![(0, 1), (0, 2), (2, 1)]

/-- The three spanning trees of the triangle: every pair of its edges. -/
abbrev triangleTrees : Finset (Finset (Fin 3)) :=
  {{0, 1}, {0, 2}, {1, 2}}

/-- `N` players on the triangle's edges, the spanning trees as the strategies of every player,
`f_{e0}(k) = k`, `f_{e1}(k) = 2`, `f_{e2}(k) = 0`. -/
abbrev triangleGame (N : ℕ) : Game where
  numPlayers := N
  numFacilities := 3
  strategies := fun _ => triangleTrees
  slope := ![1, 0, 0]
  intercept := ![0, 2, 0]

/-- Two players on the triangle's edges with the latencies of `triangleGame`, whose strategies
are the connected spanning subgraphs of the triangle: the three trees and all three edges. -/
abbrev connectedGame : Game where
  numPlayers := 2
  numFacilities := 3
  strategies := fun _ => {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}
  slope := ![1, 0, 0]
  intercept := ![0, 2, 0]

/-- Two players, four facilities, `f_e(k) = k`, and the strategies all six `2`-element subsets of
the facilities: the bases of the uniform matroid `U(2,4)`. -/
abbrev uniformGame : Game where
  numPlayers := 2
  numFacilities := 4
  strategies := fun _ => {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- The multigraph on `u = 0`, `v = 1`, `w = 2` with the edges `0` and `2` from `u` to `v` and
the edges `1` and `3` from `v` to `w`. -/
abbrev pairEnds : Fin 4 → Fin 3 × Fin 3 :=
  ![(0, 1), (1, 2), (0, 1), (1, 2)]

/-- Two players, four facilities, `f_e(k) = k`, and the strategies `{{0, 1}, {2, 3}}`, two of the
four spanning trees of `pairEnds`. -/
abbrev pairGame : Game where
  numPlayers := 2
  numFacilities := 4
  strategies := fun _ => {{0, 1}, {2, 3}}
  slope := fun _ => 1
  intercept := fun _ => 0

/-- Two players, two facilities, `f_e(k) = k`; player `0` has the one strategy `{0}`, player `1`
the one strategy `{1}`. -/
abbrev asymmetricGame : Game where
  numPlayers := 2
  numFacilities := 2
  strategies := ![{{0}}, {{1}}]
  slope := fun _ => 1
  intercept := fun _ => 0

/-- A graph on two vertices whose edge `0` joins them and whose edge `1` is a loop at `0`: its one
spanning tree is `{0}`. -/
abbrev loopEnds0 : Fin 2 → Fin 2 × Fin 2 :=
  ![(0, 1), (0, 0)]

/-- A graph on two vertices whose edge `1` joins them and whose edge `0` is a loop at `0`: its one
spanning tree is `{1}`. -/
abbrev loopEnds1 : Fin 2 → Fin 2 × Fin 2 :=
  ![(0, 0), (0, 1)]

/-- The graph of [FHU24], Instance 1 (Fig. 1): five vertices, left `0`, top left `1`, bottom left
`2`, top right `3`, bottom right `4`, and eight edges, `e0 = (0, 1)`, `e1 = (0, 2)`,
`e2 = (1, 3)`, `e3 = (2, 4)`, the diagonals `e4 = (1, 4)` and `e5 = (2, 3)`, and the parallel
edges `e6 = e7 = (3, 4)`. -/
abbrev fig1Ends : Fin 8 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (1, 3), (2, 4), (1, 4), (2, 3), (3, 4), (3, 4)]

open Classical in
/-- [FHU24], Instance 1: two players, the edges of `fig1Ends` as facilities, all of unit cost
(`f_e(k) = k`), and every spanning tree of the graph as a strategy of every player. -/
abbrev fig1Game : Game where
  numPlayers := 2
  numFacilities := 8
  strategies := fun _ => Finset.univ.filter (IsSpanningTree fig1Ends)
  slope := fun _ => 1
  intercept := fun _ => 0

/-- `witness`: for every number of players `N ≥ 1`, in particular every `N ≥ 5` that `stmt`
quantifies over, the class `graphicWithPlayers N` has a valid game, `triangleGame N`. -/
def Stmt_witness : Prop :=
  ∀ N : ℕ, 1 ≤ N → LoopGT.Witness family (graphicWithPlayers N)

/-- `known`: [FHU24], Instance 1 (Section 2, Fig. 1), is a valid graphic matroid game with two
players, and its price of anarchy is at least `12/8 = 3/2`: every value below `3/2` is exceeded,
through the equilibrium `({e0, e1, e2, e4}, {e0, e1, e3, e5})` of sum `12` and the optimum
`({e0, e2, e5, e7}, {e1, e3, e4, e6})` of sum `8`. It tests a multigraph with parallel edges, as
the constructions of [FHU24] need. -/
def Stmt_knownFig1 : Prop :=
  family.valid fig1Game ∧ graphicWithPlayers 2 fig1Game ∧
    ∀ r : ℝ, r < 3 / 2 → sumExceeds fig1Game r

/-- `distinguish`, misreading 1 (the value attained instead of reached in the limit): for every
`N ≥ 1` no valid graphic matroid game with `N` players exceeds `(5N - 2)/(2N + 1)` itself (from
[CK05], Theorem 3, since such a game is symmetric), so the attained reading would be false for
every `N`; and for every `N ≥ 1` the class has a valid game and the `NeverExceeds` part of `stmt`
holds, so `stmt` says no more than its in-the-limit part and is not refuted by the upper bound of
[CK05]. -/
def Stmt_limitNotAttained : Prop :=
  (∀ N : ℕ, 1 ≤ N →
      ¬ LoopGT.Exceeds family (graphicWithPlayers N) sumExceeds (symmetricValue N)) ∧
    ∀ N : ℕ, 1 ≤ N →
      LoopGT.Witness family (graphicWithPlayers N) ∧
        LoopGT.NeverExceeds family (graphicWithPlayers N) sumExceeds (symmetricValue N)

/-- `distinguish`, misreading 1 (the value attained instead of reached in the limit), stated on
`stmt` itself: if `stmt` fails, then for some `N ≥ 5` the valid graphic matroid games with `N`
players do not reach `(5N - 2)/(2N + 1)` in the limit. So `stmt` fails only where its open,
in-the-limit part fails, and the upper bound of [CK05], Theorem 3, does not refute it. Under the
attained reading, `¬ stmt` would follow from [CK05] alone, and this target would be the negation
of the open question. -/
def Stmt_notRefutedByUpperBound : Prop :=
  ¬ stmt → ∃ N : ℕ, 5 ≤ N ∧
    ¬ LoopGT.ExceedsInLimit family (graphicWithPlayers N) sumExceeds (symmetricValue N)

/-- `distinguish`, misreading 2 (the class widened to symmetric matroid games or to all symmetric
games): the symmetric game `uniformGame` on the bases of `U(2,4)` and the symmetric game
`pairGame` are not graphic matroid games, while `triangleGame 2` is in the class with two
players. -/
def Stmt_graphicNotMatroid : Prop :=
  uniformGame.IsSymmetric ∧ ¬ IsGraphicMatroidGame uniformGame ∧
    pairGame.IsSymmetric ∧ ¬ IsGraphicMatroidGame pairGame ∧
    graphicWithPlayers 2 (triangleGame 2)

/-- `distinguish`, misreading 3 (the strategies a subset of the spanning trees, or the connected
spanning subgraphs, or edge sets that contain a spanning tree): the spanning trees of the triangle
are exactly its three pairs of edges, so all three edges are not one; `connectedGame`, whose
strategies are the connected spanning subgraphs of the triangle, is not a graphic matroid game;
and `pairGame`, whose two strategies are spanning trees of `pairEnds`, is not one either. -/
def Stmt_exactlySpanningTrees : Prop :=
  (∀ T : Finset (Fin 3), IsSpanningTree triangleEnds T ↔ T ∈ triangleTrees) ∧
    ¬ IsGraphicMatroidGame connectedGame ∧
    (∀ T ∈ pairGame.strategies 0, IsSpanningTree pairEnds T) ∧
    ¬ IsGraphicMatroidGame pairGame

/-- `distinguish`, misreading 4 (the number of players at least `N`, at most `N`, or free): the
class at `N = 5` contains the triangle game with five players and neither the one with six nor
the one with four. -/
def Stmt_exactlyNPlayers : Prop :=
  graphicWithPlayers 5 (triangleGame 5) ∧ ¬ graphicWithPlayers 5 (triangleGame 6) ∧
    ¬ graphicWithPlayers 5 (triangleGame 4)

/-- `distinguish`, misreading 5 (spanning trees of a different graph for each player, or symmetry
dropped): each player of `asymmetricGame` has as strategies exactly the spanning trees of a graph
of its own, but the game is not a graphic matroid game. -/
def Stmt_oneGraph : Prop :=
  (∀ T, T ∈ asymmetricGame.strategies 0 ↔ IsSpanningTree loopEnds0 T) ∧
    (∀ T, T ∈ asymmetricGame.strategies 1 ↔ IsSpanningTree loopEnds1 T) ∧
    ¬ IsGraphicMatroidGame asymmetricGame

/-- `distinguish`, misreading 6 (the maximum social cost, the best or every equilibrium, or strict
equilibria instead of the worst pure Nash equilibrium of the sum): `triangleGame 2`, a game of the
class with two players, exceeds `1` for the sum social cost, through `A = ({e0,e2}, {e0,e2})`;
it does not exceed `1` for the maximum social cost; it has a pure Nash equilibrium whose sum is at
most that of every profile, so not every equilibrium exceeds `1`; and it has no strict pure Nash
equilibrium. -/
def Stmt_worstNashSum : Prop :=
  graphicWithPlayers 2 (triangleGame 2) ∧ sumExceeds (triangleGame 2) 1 ∧
    ¬ maxExceeds (triangleGame 2) 1 ∧
    (∃ A, (triangleGame 2).IsPureNash A ∧
      ∀ P, (triangleGame 2).IsProfile P →
        (triangleGame 2).sumCost A ≤ (triangleGame 2).sumCost P) ∧
    ¬ ∃ A, (triangleGame 2).IsProfile A ∧
      ∀ i, ∀ S ∈ (triangleGame 2).strategies i, S ≠ A i →
        (triangleGame 2).cost A i < (triangleGame 2).cost ((triangleGame 2).deviate A i S) i

/-- `distinguish`, misreading 7 (linear latencies only): `triangleGame 2`, whose facility `e1`
has the constant latency `f_{e1}(k) = 2`, is a valid game of the class with two players, and it
exceeds `1` for the sum social cost. -/
def Stmt_affineLatencies : Prop :=
  family.valid (triangleGame 2) ∧ graphicWithPlayers 2 (triangleGame 2) ∧
    (triangleGame 2).intercept 1 ≠ 0 ∧ sumExceeds (triangleGame 2) 1

/-- `distinguish`, misreading 8 (the value computed in `ℕ` or misparenthesised, "for some `N`",
or another range of `N`): `symmetricValue 5 = 23/11` and `symmetricValue 8 = 38/17` in `ℝ`, and
`stmt` implies its instance at `N = 5` and at `N = 6`, each on its own. -/
def Stmt_valueAndRange : Prop :=
  symmetricValue 5 = 23 / 11 ∧ symmetricValue 8 = 38 / 17 ∧
    (stmt → LoopGT.ExceedsInLimit family (graphicWithPlayers 5) sumExceeds (symmetricValue 5)) ∧
    (stmt → LoopGT.ExceedsInLimit family (graphicWithPlayers 6) sumExceeds (symmetricValue 6))

end LoopGT.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers.Calibration
