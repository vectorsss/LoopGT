module

public import LoopGT.Domains.AffineCongestion.Setup

/-!
# Challenge `paving_matroid_symmetric`

The question: for symmetric congestion games in which the strategies of every player are the
bases of a paving matroid on the facilities (a matroid whose circuits all have at least as many
elements as its rank), with affine latencies `f_e(k) = a_e * k + b_e`, `a_e, b_e ≥ 0`, what is the
worst-case pure price of anarchy of the sum social cost, `PoA_paving`?

Here `PoA_paving` is the supremum, over the valid games `G` of the Setup that are symmetric paving
matroid games (`IsPavingMatroidGame` below), with any number of players, over the pure Nash
equilibria `A` and the pure strategy profiles `P` of `G`, of `Sum(A) / Sum(P)`, stated through
`sumExceeds` of the Setup.

The source of the question and of both published bounds:

  B. Hao and C. Michini, *Price of anarchy in paving matroid congestion games*, ACM Transactions
  on Economics and Computation 14(3) (2026), pp. 1-25, https://doi.org/10.1145/3787968 (cited
  below as [HM26]); conference version in SAGT 2024, LNCS 15156, pp. 353-370,
  https://doi.org/10.1007/978-3-031-71033-9_20. The journal version was not open; the manuscript
  submitted to the journal, https://optimization-online.org/wp-content/uploads/2023/11/TEAC_Matroid.pdf,
  was read (Sections 1, 2, 3, 4, the statement of Section 5 and Section 6), and the numbering
  below is the manuscript's.

* lower, `PoA_paving ≥ 13/9`: [HM26], Theorem 1.1 ("The worst-case PoA of symmetric paving
  matroid congestion games with affine delay functions is at least 13/9"), proved in Section 4 by
  one instance with `N = 6` players, 13 resources and a paving matroid of rank 3, whose pure Nash
  equilibrium costs 26 and whose social optimum costs 18. It improves the value `≈ 1.35` of
  symmetric `k`-uniform matroid games (de Jong, Kern, Steenhuisen and Uetz, WAOA 2017), as quoted
  in [HM26], Section 4.
* upper, `PoA_paving ≤ 17/7`: [HM26], Theorem 1.3 ("The PoA of symmetric paving matroid
  congestion games with affine delay functions is at most 17/7"), proved in Section 5. [HM26],
  Remark 2 and Section 6, conjecture that `17/7` is not tight.

A solution with the value `c` proves `lower c`, `PoA_paving ≥ c` with `c > 13/9`, or `upper c`,
`PoA_paving ≤ c` with `c < 17/7`.

## The model of [HM26], Section 2, and how it maps to the Setup

* A matroid is a pair `(R', I)` of a finite ground set and a nonempty family of independent sets,
  closed under subsets and with the augmentation property; a basis is an inclusion-wise maximal
  independent set, the rank `r(M)` is the common size of the bases, and a circuit is an
  inclusion-wise minimal dependent set. These are Mathlib's `Matroid`, `Matroid.IsBase`,
  `Matroid.eRank` (the `ℕ∞`-valued size of every base) and `Matroid.IsCircuit` (a minimal set
  that is not independent and lies in the ground set), here on the facilities
  `Fin G.numFacilities`.
* "A matroid is called paving matroid if every circuit of M has cardinality r(M) or r(M) + 1"
  ([HM26], Section 2). A circuit minus one element is independent, so no circuit has more than
  `r(M) + 1` elements, and the definition is the question's: every circuit has at least `r(M)`
  elements. `IsPaving` below states the question's form, `r(M) ≤ |C|`, in `ℕ∞`.
* "A matroid congestion game is a congestion game where the strategy set of each player i is the
  set of bases B_i of a given matroid M_i = (R_i ⊆ R, I_i)"; it is a paving matroid congestion
  game if every `M_i` is paving, and symmetric if all players have the same strategy set. The
  ground set of the matroid may be a proper subset of the facilities; a facility outside it is in
  no strategy. `IsPavingMatroidGame G` says that one paving matroid `M` on the facilities has, for
  every player, exactly its bases as strategies, so the game is symmetric. A base of a matroid on
  the finite type `Fin G.numFacilities` is finite, so every base is the set of some `Finset`, a
  strategy of the Setup.
* The delays are `d_r(x) = a_r x + b_r` with `a_r ≥ 0` and `b_r ≥ 0` ([HM26], Section 4), the
  Setup's latencies and its `Valid`. [HM26] has `N` players, `[N] = {1, ..., N}`, the Setup's
  `numPlayers_pos`; every matroid has a base (Mathlib's `Matroid.exists_isBase`), so a game of the
  class has the Setup's `strategies_nonempty`.
* A pure Nash equilibrium is a state at which no player lowers its cost by a unilateral switch to
  another basis, with a weak inequality ([HM26], Section 2, `cost_s(s_i) ≤ cost_s̃(s̃_i)`), the
  Setup's `IsPureNash`. The social cost is `∑_r s_r d_r(s_r)`, the sum of the players' costs, the
  Setup's `sumCost`. The PoA is "the maximum ratio cost(f) / cost(o) such that o is a SO and f is
  a PNE", the supremum over the class that `sumExceeds` states.

Why the worst-case relation is meaningful (`LoopGT.Core`): `sumExceeds G r` gets weaker as `r`
decreases on valid games, since `Sum(P) ≥ 0` there (`a_e, b_e ≥ 0`), so `r' ≤ r` gives
`r' * Sum(P) ≤ r * Sum(P)`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric

/-- `M` is a paving matroid ([HM26], Section 2): every circuit `C` of `M` has at least as many
elements as the rank of `M`, `r(M) ≤ |C|`, both counted in `ℕ∞`. -/
def IsPaving {α : Type} (M : Matroid α) : Prop :=
  ∀ C, M.IsCircuit C → M.eRank ≤ C.encard

/-- `G` is a symmetric paving matroid congestion game ([HM26], Section 2): some paving matroid `M`
on the facilities has its bases as the strategies of every player, so all players have the same
strategy set. The ground set of `M` may leave out facilities, which are then in no strategy. -/
def IsPavingMatroidGame (G : Game) : Prop :=
  ∃ M : Matroid (Fin G.numFacilities), IsPaving M ∧
    ∀ i (T : Finset (Fin G.numFacilities)),
      T ∈ G.strategies i ↔ M.IsBase (T : Set (Fin G.numFacilities))

/-- The published lower bound, `13/9`. [HM26], Theorem 1.1: "The worst-case PoA of symmetric paving
matroid congestion games with affine delay functions is at least 13/9." The proof (Section 4)
gives a symmetric game with `N = 6` players on a paving matroid of rank 3 over 13 resources, with
the delays `d_{r_1}(x) = 1` and `d_{r_i}(x) = x` for `i ≥ 2`, a pure Nash equilibrium of social
cost 26 and a state of social cost 18. Every value below `13/9` is thus exceeded by that game,
which is what `ExceedsInLimit` with `13/9` states. -/
def lowerBaseline : ℝ := 13 / 9

/-- The published upper bound, `17/7`. [HM26], Theorem 1.3: "The PoA of symmetric paving matroid
congestion games with affine delay functions is at most 17/7." -/
def upperBaseline : ℝ := 17 / 7

/-- `c` is a lower bound above `lowerBaseline` ([HM26], Theorem 1.1) on `PoA_paving`: `c > 13/9`,
and for every `b < c` some valid symmetric paving matroid game has a pure Nash equilibrium `A` and
a profile `P` with `Sum(A) > b * Sum(P)`. That is, `PoA_paving ≥ c`. -/
def lower (c : Rat) : Prop :=
  LoopGT.RaisesLowerBoundInLimit family IsPavingMatroidGame sumExceeds (c : ℝ) lowerBaseline

/-- `c` is an upper bound below `upperBaseline` ([HM26], Theorem 1.3) on `PoA_paving`: `c < 17/7`,
and every valid symmetric paving matroid game, every pure Nash equilibrium `A` and every profile
`P` of it satisfy `Sum(A) ≤ c * Sum(P)`. That is, `PoA_paving ≤ c`. A valid game of the class
exists, for example the instance of [HM26], Section 4, so this is not vacuous. -/
def upper (c : Rat) : Prop :=
  LoopGT.LowersUpperBound family IsPavingMatroidGame sumExceeds (c : ℝ) upperBaseline

end LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric
