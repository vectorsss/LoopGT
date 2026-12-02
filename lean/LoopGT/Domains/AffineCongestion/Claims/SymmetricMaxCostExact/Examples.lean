module

public import LoopGT.Domains.AffineCongestion.Claims.SymmetricMaxCostExact
public import LoopGT.Domains.AffineCongestion.Lemmas.UpperBounds

/-!
# Claim `symmetric_max_cost_exact`: the games of the lower bounds for `N = 2` and `N = 1`

* `N = 2`: five facilities with intercepts `0` and slopes `3, 1, 2, 1, 2`, and the common
  strategies `{0, 1, 3}`, `{2, 4}`, `{1, 2}` and `{3, 4}`. The profile
  `A = ({0, 1, 3}, {2, 4})` is a pure Nash equilibrium with costs `5` and `4`, and the profile
  `P = ({1, 2}, {3, 4})` has costs `3` and `3`, so `Max(A) = 5/3 Max(P)`.
* `N = 1`: one facility of slope `1` and the one strategy `{0}`; `Max(A) = Max(P) = 1`.

The costs are computed in natural numbers (`natCost`) and decided.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.SymmetricMaxCostExact

open Finset

/-- A symmetric game with `n` players and `m` facilities, the common strategies `S`, natural
slopes `s` and intercepts `0`. -/
def natGame (n m : ℕ) (S : Finset (Finset (Fin m))) (s : Fin m → ℕ) : Game where
  numPlayers := n
  numFacilities := m
  strategies := fun _ => S
  slope := fun e => (s e : ℝ)
  intercept := fun _ => 0

/-- The cost of player `i` at `X` in `natGame n m S s`, in natural numbers. -/
def natCost {n m : ℕ} (s : Fin m → ℕ) (X : Fin n → Finset (Fin m)) (i : Fin n) : ℕ :=
  ∑ e ∈ X i, s e * (univ.filter fun j => e ∈ X j).card

theorem natGame_isSymmetric (n m : ℕ) (S : Finset (Finset (Fin m))) (s : Fin m → ℕ) :
    (natGame n m S s).IsSymmetric := fun _ _ => rfl

theorem natGame_valid {n m : ℕ} (hn : 1 ≤ n) {S : Finset (Finset (Fin m))} (hS : S.Nonempty)
    (s : Fin m → ℕ) : (natGame n m S s).Valid where
  numPlayers_pos := hn
  strategies_nonempty := fun _ => hS
  slope_nonneg := fun e => Nat.cast_nonneg (s e)
  intercept_nonneg := fun _ => le_rfl

theorem natGame_cost (n m : ℕ) (S : Finset (Finset (Fin m))) (s : Fin m → ℕ)
    (X : Fin n → Finset (Fin m)) (i : Fin n) :
    (natGame n m S s).cost X i = (natCost s X i : ℝ) := by
  simp only [Game.cost, Game.latency, Game.load, natCost, natGame, add_zero]
  push_cast
  rfl

theorem natGame_isProfile {n m : ℕ} {S : Finset (Finset (Fin m))} {s : Fin m → ℕ}
    {X : Fin n → Finset (Fin m)} (hX : ∀ i, X i ∈ S) : (natGame n m S s).IsProfile X := hX

/-- `X` is a pure Nash equilibrium of `natGame n m S s` if it is a profile and no switch lowers a
cost, in natural numbers. -/
theorem natGame_isPureNash {n m : ℕ} {S : Finset (Finset (Fin m))} {s : Fin m → ℕ}
    {X : Fin n → Finset (Fin m)} (hX : ∀ i, X i ∈ S)
    (h : ∀ i, ∀ T ∈ S, natCost s X i ≤ natCost s (Function.update X i T) i) :
    (natGame n m S s).IsPureNash X := by
  refine ⟨hX, fun i T hT => ?_⟩
  have e1 := natGame_cost n m S s X i
  have e2 := natGame_cost n m S s (Function.update X i T) i
  have h' : (natCost s X i : ℝ) ≤ natCost s (Function.update X i T) i := by
    exact_mod_cast h i T hT
  exact (e1.trans_le h').trans e2.symm.le

/-- The maximum social cost of a profile at which every player pays `c`. -/
theorem natGame_maxCost {n m : ℕ} (hn : 1 ≤ n) {S : Finset (Finset (Fin m))} (hS : S.Nonempty)
    {s : Fin m → ℕ} {X : Fin n → Finset (Fin m)} {c : ℕ} (h : ∀ i, natCost s X i = c) :
    (natGame n m S s).maxCost X = c := by
  have hc : ∀ i : Fin n, (natGame n m S s).cost X i = c := fun i => by
    rw [natGame_cost, h i]
  refine le_antisymm ((natGame n m S s).maxCost_le (natGame_valid hn hS s)
    fun i => (hc i).le) ?_
  exact le_of_eq_of_le (hc ⟨0, hn⟩).symm ((natGame n m S s).cost_le_maxCost X ⟨0, hn⟩)

/-- The common strategies of the game with two players. -/
def strats2 : Finset (Finset (Fin 5)) := {{0, 1, 3}, {2, 4}, {1, 2}, {3, 4}}

/-- The slopes of the game with two players. -/
def slopes2 : Fin 5 → ℕ := ![3, 1, 2, 1, 2]

/-- The equilibrium of the game with two players. -/
def eq2 : Fin 2 → Finset (Fin 5) := ![{0, 1, 3}, {2, 4}]

/-- The optimum of the game with two players. -/
def opt2 : Fin 2 → Finset (Fin 5) := ![{1, 2}, {3, 4}]

theorem strats2_nonempty : strats2.Nonempty := ⟨{0, 1, 3}, by decide⟩

theorem game2_isPureNash : (natGame 2 5 strats2 slopes2).IsPureNash eq2 :=
  natGame_isPureNash (by decide) (by decide)

theorem game2_isProfile : (natGame 2 5 strats2 slopes2).IsProfile opt2 :=
  natGame_isProfile (by decide)

theorem game2_maxCost_eq : 5 ≤ (natGame 2 5 strats2 slopes2).maxCost eq2 := by
  have h := (natGame 2 5 strats2 slopes2).cost_le_maxCost eq2 ⟨0, by decide⟩
  have hc := natGame_cost 2 5 strats2 slopes2 eq2 ⟨0, by decide⟩
  have : natCost slopes2 eq2 ⟨0, by decide⟩ = 5 := by decide
  rw [this] at hc
  have hc' : (natGame 2 5 strats2 slopes2).cost eq2 ⟨0, by decide⟩ = 5 :=
    hc.trans (by norm_num)
  exact le_of_eq_of_le hc'.symm h

theorem game2_maxCost_opt : (natGame 2 5 strats2 slopes2).maxCost opt2 = 3 := by
  have := natGame_maxCost (by norm_num) strats2_nonempty (s := slopes2) (X := opt2) (c := 3)
    (by decide)
  rw [this]
  norm_num

/-- The only profile of the game with one player. -/
def prof1 : Fin 1 → Finset (Fin 1) := fun _ => {0}

theorem game1_isPureNash : (natGame 1 1 {{0}} fun _ => 1).IsPureNash prof1 :=
  natGame_isPureNash (by decide) (by decide)

theorem game1_isProfile : (natGame 1 1 {{0}} fun _ => 1).IsProfile prof1 :=
  natGame_isProfile (by decide)

theorem game1_maxCost : (natGame 1 1 {{0}} fun _ => 1).maxCost prof1 = 1 := by
  have := natGame_maxCost le_rfl (Finset.singleton_nonempty ({0} : Finset (Fin 1)))
    (s := fun _ => 1) (X := prof1) (c := 1)
    (by decide)
  rw [this]
  norm_num

end LoopGT.AffineCongestion.SymmetricMaxCostExact
