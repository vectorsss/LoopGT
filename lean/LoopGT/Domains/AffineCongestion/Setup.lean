module

public import Mathlib
public import LoopGT.Core

/-!
# Domain `affine_congestion`: Setup

Definitions only: atomic (unweighted) congestion games with affine latency functions, their pure
Nash equilibria, the two social costs and the pure price of anarchy, after

  G. Christodoulou and E. Koutsoupias, *The price of anarchy of finite congestion games*,
  STOC 2005, pp. 67-73, https://doi.org/10.1145/1060590.1060600 (cited below as [CK05]).

Scope: the model of [CK05], Section 2, with the linear latency functions of Section 1.1 and
Section 2, `f_e(k) = a_e * k + b_e` with `a_e, b_e ≥ 0`, and the pure Nash equilibria of
Section 3. The polynomial latencies of Section 4 and the mixed equilibria of Section 5 are not
part of this domain.

Degenerate instances that the standing assumptions `Valid` exclude, because the model of [CK05]
does not have them (`domains/affine_congestion/setup_review.md`):

* no players: [CK05], Section 2, writes the player set as `N = {1, ..., n}`;
* a player without strategies: a pure strategy profile has "one strategy for each player"
  ([CK05], Section 2), so every `Σ_i` is nonempty;
* a negative latency coefficient: `f_e(k) = a_e * k + b_e` "for nonnegative constants `a_e` and
  `b_e`" ([CK05], Section 2; also Section 1.1).

DRAFT until the review in `domains/affine_congestion/setup_review.md` is complete. After the
review this file is sealed or listed in `FROZEN`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion

/-- A congestion game `(N, E, (Σ_i)_{i ∈ N}, (f_e)_{e ∈ E})` of [CK05], Section 2, with affine
latencies. The players are `Fin numPlayers` (the source's `N = {1, ..., n}`, indexed from `0`
here), the facilities are `Fin numFacilities` (the source's `E`), a pure strategy is a set of
facilities, and the latency of facility `e` when `k` players use it is
`slope e * k + intercept e` (the source's `f_e(k) = a_e * k + b_e`). -/
structure Game where
  /-- The number of players `n = |N|`. -/
  numPlayers : ℕ
  /-- The number of facilities `|E|`. -/
  numFacilities : ℕ
  /-- The pure strategies `Σ_i ⊆ 2^E` of player `i`: each strategy is a set of facilities. -/
  strategies : Fin numPlayers → Finset (Finset (Fin numFacilities))
  /-- The coefficient `a_e` of the latency `f_e(k) = a_e * k + b_e`. -/
  slope : Fin numFacilities → ℝ
  /-- The constant term `b_e` of the latency `f_e(k) = a_e * k + b_e`. -/
  intercept : Fin numFacilities → ℝ

namespace Game

/-- The standing assumptions of [CK05], Section 2: at least one player, every player has at
least one pure strategy, and the latency coefficients `a_e` and `b_e` are nonnegative. -/
structure Valid (G : Game) : Prop where
  /-- At least one player: `N = {1, ..., n}` with `n ≥ 1`. -/
  numPlayers_pos : 0 < G.numPlayers
  /-- Every player has a pure strategy: `Σ_i ≠ ∅`. -/
  strategies_nonempty : ∀ i, (G.strategies i).Nonempty
  /-- `a_e ≥ 0` for every facility `e`. -/
  slope_nonneg : ∀ e, 0 ≤ G.slope e
  /-- `b_e ≥ 0` for every facility `e`. -/
  intercept_nonneg : ∀ e, 0 ≤ G.intercept e

/-- An assignment of a set of facilities to every player. It is a pure strategy profile
`A = (A_1, ..., A_n)` of [CK05], Section 2, when `IsProfile` holds. -/
abbrev Profile (G : Game) : Type := Fin G.numPlayers → Finset (Fin G.numFacilities)

/-- `A` is a pure strategy profile: every player `i` plays one of its own strategies,
`A_i ∈ Σ_i`. -/
def IsProfile (G : Game) (A : G.Profile) : Prop :=
  ∀ i, A i ∈ G.strategies i

/-- `n_e(A)`: the number of players `i` whose strategy `A_i` contains the facility `e`. -/
def load (G : Game) (A : G.Profile) (e : Fin G.numFacilities) : ℕ :=
  (Finset.univ.filter fun i => e ∈ A i).card

/-- The latency `f_e(k) = a_e * k + b_e` of facility `e` when `k` players use it. -/
def latency (G : Game) (e : Fin G.numFacilities) (k : ℕ) : ℝ :=
  G.slope e * k + G.intercept e

/-- The cost of player `i` at `A`: `c_i(A) = ∑_{e ∈ A_i} f_e(n_e(A))` ([CK05], Section 2). -/
def cost (G : Game) (A : G.Profile) (i : Fin G.numPlayers) : ℝ :=
  ∑ e ∈ A i, G.latency e (G.load A e)

/-- The profile `(A_{-i}, S)`: player `i` switches from `A_i` to `S`, every other player keeps its
strategy. -/
def deviate (G : Game) (A : G.Profile) (i : Fin G.numPlayers)
    (S : Finset (Fin G.numFacilities)) : G.Profile :=
  Function.update A i S

/-- `A` is a pure Nash equilibrium ([CK05], Section 2): a pure strategy profile at which no player
lowers its cost by a unilateral switch to another of its pure strategies,
`∀ i ∈ N, ∀ S ∈ Σ_i, c_i(A) ≤ c_i(A_{-i}, S)`. The inequality is weak, as in the source. -/
def IsPureNash (G : Game) (A : G.Profile) : Prop :=
  G.IsProfile A ∧ ∀ i, ∀ S ∈ G.strategies i, G.cost A i ≤ G.cost (G.deviate A i S) i

/-- The sum social cost `Sum(A) = ∑_{i ∈ N} c_i(A)` ([CK05], Section 2): `n` times the average
player cost. -/
def sumCost (G : Game) (A : G.Profile) : ℝ :=
  ∑ i, G.cost A i

/-- The maximum social cost `Max(A) = max_{i ∈ N} c_i(A)` ([CK05], Section 2). The supremum is
over the finite set of players, so it is their maximum when there is at least one player, which
`Valid` requires. -/
noncomputable def maxCost (G : Game) (A : G.Profile) : ℝ :=
  ⨆ i, G.cost A i

/-- The game is symmetric (single-commodity, [CK05], Section 2): all players have the same set of
pure strategies, `Σ_i = Σ` for every `i`. -/
def IsSymmetric (G : Game) : Prop :=
  ∀ i j, G.strategies i = G.strategies j

end Game

/-- The domain as a `Family`: the congestion games with affine latencies, under the standing
assumptions `Game.Valid`. -/
def family : LoopGT.Family where
  Inst := Game
  valid := Game.Valid

/-!
## The pure price of anarchy

[CK05], Section 2, defines the pure price of anarchy of the average social cost of a class of
games as the supremum, over the games of the class and their pure Nash equilibria `A`, of
`Sum(A) / opt`, where `opt = min_P Sum(P)` over the pure strategy profiles `P`; likewise for the
maximum social cost. Following `LoopGT.Core`, the supremum is stated through a relation
`exceeds G r`: the game `G` has a value above `r`, that is, some pure Nash equilibrium `A` of `G`
and some pure strategy profile `P` of `G` satisfy `r * Sum(P) < Sum(A)`.

For `r ≥ 0` this is `r * opt < Sum(A)`: `opt` is attained, since a game has finitely many
profiles, and `r * Sum(P) ≥ r * opt` for every `P`. No division is needed, so a game whose
optimum costs `0` has no value above any `r ≥ 0`; in such a game every pure Nash equilibrium
costs `0` as well.

Both relations get weaker as `r` decreases on valid games: costs are nonnegative there, because
`a_e, b_e ≥ 0`, so `r' ≤ r` gives `r' * Sum(P) ≤ r * Sum(P)`.
-/

/-- The game `G` has a value above `r` for the sum social cost: some pure Nash equilibrium `A` and
some pure strategy profile `P` of `G` satisfy `Sum(A) > r * Sum(P)`. The pure price of anarchy of
the average social cost of a class is above `r` exactly when some valid game of the class
satisfies this. -/
def sumExceeds (G : Game) (r : ℝ) : Prop :=
  ∃ A, G.IsPureNash A ∧ ∃ P, G.IsProfile P ∧ r * G.sumCost P < G.sumCost A

/-- The game `G` has a value above `r` for the maximum social cost: some pure Nash equilibrium `A`
and some pure strategy profile `P` of `G` satisfy `Max(A) > r * Max(P)`. The pure price of
anarchy of the maximum social cost of a class is above `r` exactly when some valid game of the
class satisfies this. -/
def maxExceeds (G : Game) (r : ℝ) : Prop :=
  ∃ A, G.IsPureNash A ∧ ∃ P, G.IsProfile P ∧ r * G.maxCost P < G.maxCost A

end LoopGT.AffineCongestion
