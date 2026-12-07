module

public import LoopGT.Domains.AffineCongestion.Claims.MaxCostSeriesParallelSymmetricUpper2

/-!
# Solution `max_cost_series_parallel_symmetric_upper_2`: facts about the costs

Double counting of the players on a facility, the cost of a unilateral deviation, the bounds
between a player's cost and the maximum cost, and the inequality on one facility that gives the
factor `2`: `max 0 (4 o - f) * f_e(f + 1) ≤ 6 o f_e(o)` for natural loads `o`, `f`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricUpper2

open Finset

variable (G : Game)

/-- Double counting: summing `g` over the facilities of each player is summing it over the
facilities, each weighted by its load. -/
theorem sum_sum_mem_eq (X : G.Profile) (g : Fin G.numFacilities → ℝ) :
    ∑ i, ∑ e ∈ X i, g e = ∑ e, (G.load X e : ℝ) * g e := by
  have h : ∀ i, ∑ e ∈ X i, g e = ∑ e, if e ∈ X i then g e else 0 := fun i => by
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The sum social cost as a sum over the facilities: `Sum(X) = ∑_e n_e(X) f_e(n_e(X))`. -/
theorem sumCost_eq (X : G.Profile) :
    G.sumCost X = ∑ e, (G.load X e : ℝ) * G.latency e (G.load X e) :=
  sum_sum_mem_eq G X fun e => G.latency e (G.load X e)

/-- The cost of a deviation to `S` is at most the latency of each facility of `S` at its load plus
one. -/
theorem cost_deviate_le (hG : G.Valid) (A : G.Profile) (i : Fin G.numPlayers)
    (S : Finset (Fin G.numFacilities)) :
    G.cost (G.deviate A i S) i ≤ ∑ e ∈ S, G.latency e (G.load A e + 1) := by
  unfold Game.cost
  rw [show G.deviate A i S i = S by simp [Game.deviate]]
  refine Finset.sum_le_sum fun e _ => ?_
  have hload : G.load (G.deviate A i S) e ≤ G.load A e + 1 := by
    unfold Game.load Game.deviate
    calc (univ.filter fun j => e ∈ Function.update A i S j).card
        ≤ (insert i (univ.filter fun j => e ∈ A j)).card := by
          refine Finset.card_le_card fun j hj => ?_
          by_cases hji : j = i
          · rw [hji]
            exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rwa [Function.update_of_ne hji] at hj
      _ ≤ (univ.filter fun j => e ∈ A j).card + 1 := Finset.card_insert_le _ _
  unfold Game.latency
  have hcast : (G.load (G.deviate A i S) e : ℝ) ≤ (G.load A e + 1 : ℕ) := by
    exact_mod_cast hload
  have := hG.slope_nonneg e
  nlinarith

/-- A player's cost is at most the maximum cost. -/
theorem cost_le_maxCost (X : G.Profile) (i : Fin G.numPlayers) : G.cost X i ≤ G.maxCost X :=
  le_ciSup (Set.finite_range _).bddAbove i

/-- The sum social cost is at most `n` times the maximum cost. -/
theorem sumCost_le (X : G.Profile) :
    G.sumCost X ≤ G.numPlayers * G.maxCost X := by
  unfold Game.sumCost
  calc ∑ i, G.cost X i ≤ ∑ _i : Fin G.numPlayers, G.maxCost X :=
        Finset.sum_le_sum fun i _ => cost_le_maxCost G X i
    _ = G.numPlayers * G.maxCost X := by simp

/-- The inequality on one facility, in natural loads: `(4 o - f) (f + 1) ≤ 6 o²`. -/
theorem key_nat (o f : ℕ) : (4 * (o : ℝ) - f) * (f + 1) ≤ 6 * (o : ℝ) ^ 2 := by
  have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  rcases Nat.lt_or_ge o 2 with ho | ho
  · interval_cases o
    · simp only [Nat.cast_zero]
      nlinarith
    · rcases Nat.lt_or_ge f 2 with hf | hf
      · interval_cases f <;> norm_num
      · have : (2 : ℝ) ≤ f := by exact_mod_cast hf
        push_cast
        nlinarith
  · have : (2 : ℝ) ≤ o := by exact_mod_cast ho
    nlinarith [sq_nonneg ((f : ℝ) - 2 * o)]

/-- The inequality on one facility with latency `a k + b`, `a, b ≥ 0`:
`max 0 (4 o - f) * (a (f + 1) + b) ≤ 6 o (a o + b)`. -/
theorem edge_le (o f : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max 0 (4 * (o : ℝ) - f) * (a * ((f : ℝ) + 1) + b) ≤ 6 * o * (a * o + b) := by
  have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have ho0 : (0 : ℝ) ≤ o := Nat.cast_nonneg o
  have key := key_nat o f
  rcases le_total (4 * (o : ℝ) - f) 0 with h | h
  · rw [max_eq_left h, zero_mul]
    positivity
  · rw [max_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_left key ha, mul_nonneg hb hf0, mul_nonneg hb ho0]

end LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricUpper2
