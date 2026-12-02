module

public import LoopGT.Domains.AffineCongestion.Setup

/-!
# Domain `affine_congestion`: basic lemmas

Facts about the costs of the Setup that the upper bounds use: double counting of the players
on a facility, the cost of a unilateral deviation, the social costs as sums over the facilities,
and Lemma 1 of [CK05] in the form `3 β (α + 1) ≤ α² + 5 β²` for natural numbers `α`, `β`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion

open Finset

namespace Game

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

/-- The load of a facility `e ∈ S` after player `i` switches to `S`: unchanged if `i` already used
`e`, one more otherwise. -/
theorem load_deviate_of_mem (A : G.Profile) (i : Fin G.numPlayers)
    (S : Finset (Fin G.numFacilities)) {e : Fin G.numFacilities} (he : e ∈ S) :
    G.load (G.deviate A i S) e = if e ∈ A i then G.load A e else G.load A e + 1 := by
  unfold load deviate
  have hset : (univ.filter fun j => e ∈ Function.update A i S j) =
      insert i (univ.filter fun j => e ∈ A j) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [he]
    · simp [hj]
  rw [hset]
  split_ifs with hi
  · rw [Finset.insert_eq_of_mem (by simpa using hi)]
  · rw [Finset.card_insert_of_notMem (by simpa using hi)]

/-- The latency is monotone in the load when the slope is nonnegative. -/
theorem latency_mono {e : Fin G.numFacilities} (he : 0 ≤ G.slope e) {k l : ℕ} (hkl : k ≤ l) :
    G.latency e k ≤ G.latency e l := by
  unfold latency
  have : (k : ℝ) ≤ l := by exact_mod_cast hkl
  nlinarith

/-- The cost of a deviation to `S`: every facility of `S` gets the latency of its load plus one,
except those that the player already used. -/
theorem cost_deviate (A : G.Profile) (i : Fin G.numPlayers) (S : Finset (Fin G.numFacilities)) :
    G.cost (G.deviate A i S) i =
      ∑ e ∈ S, (G.latency e (G.load A e) + if e ∈ A i then 0 else G.slope e) := by
  unfold cost
  rw [show G.deviate A i S i = S by simp [deviate]]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [G.load_deviate_of_mem A i S he]
  unfold latency
  split_ifs <;> push_cast <;> ring

/-- The cost of a deviation to `S` is at most the latency of each facility of `S` at its load plus
one. -/
theorem cost_deviate_le (hG : G.Valid) (A : G.Profile) (i : Fin G.numPlayers)
    (S : Finset (Fin G.numFacilities)) :
    G.cost (G.deviate A i S) i ≤ ∑ e ∈ S, G.latency e (G.load A e + 1) := by
  rw [G.cost_deviate]
  refine Finset.sum_le_sum fun e _ => ?_
  have h : G.latency e (G.load A e + 1) = G.latency e (G.load A e) + G.slope e := by
    unfold latency
    push_cast
    ring
  rw [h]
  have := hG.slope_nonneg e
  split_ifs <;> linarith

/-- The sum social cost as a sum over the facilities: `Sum(X) = ∑_e n_e(X) f_e(n_e(X))`. -/
theorem sumCost_eq (X : G.Profile) :
    G.sumCost X = ∑ e, (G.load X e : ℝ) * G.latency e (G.load X e) :=
  G.sum_sum_mem_eq X fun e => G.latency e (G.load X e)

/-- Costs are nonnegative on valid games. -/
theorem cost_nonneg (hG : G.Valid) (X : G.Profile) (i : Fin G.numPlayers) : 0 ≤ G.cost X i := by
  unfold cost latency
  refine Finset.sum_nonneg fun e _ => ?_
  have := hG.slope_nonneg e
  have := hG.intercept_nonneg e
  positivity

/-- The sum social cost is nonnegative on valid games. -/
theorem sumCost_nonneg (hG : G.Valid) (X : G.Profile) : 0 ≤ G.sumCost X :=
  Finset.sum_nonneg fun i _ => G.cost_nonneg hG X i

end Game

/-- Lemma 1 of [CK05], cleared of denominators: `3 β (α + 1) ≤ α² + 5 β²` for natural numbers. -/
theorem lemma1 (α β : ℕ) : 3 * (β : ℝ) * (α + 1) ≤ (α : ℝ) ^ 2 + 5 * (β : ℝ) ^ 2 := by
  rcases Nat.lt_or_ge β 2 with hβ | hβ
  · have key : 3 * β * (α + 1) ≤ α ^ 2 + 5 * β ^ 2 := by
      interval_cases β
      · simp
      · rcases Nat.lt_or_ge α 2 with hα | hα
        · interval_cases α <;> simp
        · nlinarith
    exact_mod_cast key
  · have hβ' : (2 : ℝ) ≤ β := by exact_mod_cast hβ
    nlinarith [sq_nonneg (2 * (α : ℝ) - 3 * β), mul_nonneg (by linarith : (0 : ℝ) ≤ β)
      (by linarith : (0 : ℝ) ≤ 11 * β - 12)]

end LoopGT.AffineCongestion
