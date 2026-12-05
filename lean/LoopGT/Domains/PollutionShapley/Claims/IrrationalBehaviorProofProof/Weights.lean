module

public import Mathlib

/-!
# Solution `irrational_behavior_proof_proof`: the weights of the Shapley value

The Shapley weights `w(k) = (n - k)! (k - 1)! / n!` of the coalitions `K ∋ i` of size `k` sum
to `1`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley.IrrationalBehaviorProofProof

open Finset

/-- The Shapley weight `(n - k)! (k - 1)! / n!` of a coalition `K` of `k` players among `n`. -/
noncomputable def weight (n : ℕ) (K : Finset (Fin n)) : ℝ :=
  ((n - K.card).factorial * (K.card - 1).factorial : ℝ) / (n.factorial : ℝ)

theorem weight_nonneg (n : ℕ) (K : Finset (Fin n)) : 0 ≤ weight n K := by
  unfold weight; positivity

/-- A sum over the coalitions that contain `i` is a sum over the subsets of the other players. -/
theorem sum_filter_mem_eq {n : ℕ} (i : Fin n) (g : Finset (Fin n) → ℝ) :
    ∑ K ∈ (univ : Finset (Finset (Fin n))).filter (fun K => i ∈ K), g K =
      ∑ L ∈ (univ.erase i).powerset, g (insert i L) := by
  symm
  apply Finset.sum_nbij' (fun L => insert i L) (fun K => K.erase i)
  · intro L _; simp
  · intro K _
    simpa using Finset.erase_subset_erase i (subset_univ K)
  · intro L hL
    have hiL : i ∉ L := fun h => by
      have := (mem_powerset.mp hL) h; simp at this
    exact Finset.erase_insert hiL
  · intro K hK
    exact Finset.insert_erase (mem_filter.mp hK).2
  · intro L _; rfl

/-- The Shapley weights of the coalitions that contain `i` sum to `1`. -/
theorem sum_weight {n : ℕ} (i : Fin n) :
    ∑ K ∈ (univ : Finset (Finset (Fin n))).filter (fun K => i ∈ K), weight n K = 1 := by
  have hn : n ≠ 0 := by have := i.pos; omega
  rw [sum_filter_mem_eq]
  have hcard : ∀ L ∈ (univ.erase i).powerset, weight n (insert i L) =
      (fun m : ℕ => ((n - (m + 1)).factorial * m.factorial : ℝ) / (n.factorial : ℝ)) L.card := by
    intro L hL
    have hiL : i ∉ L := fun h => by
      have := (mem_powerset.mp hL) h; simp at this
    simp only [weight, card_insert_of_notMem hiL, Nat.add_sub_cancel]
  rw [sum_congr rfl hcard, Finset.sum_powerset_apply_card
    (fun m : ℕ => ((n - (m + 1)).factorial * m.factorial : ℝ) / (n.factorial : ℝ))]
  have hc : (univ.erase i).card = n - 1 := by simp
  rw [hc, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
  have hterm : ∀ m ∈ range n, ((n - 1).choose m) •
      (((n - (m + 1)).factorial * m.factorial : ℝ) / (n.factorial : ℝ)) = 1 / n := by
    intro m hm
    have hm' : m ≤ n - 1 := by have := mem_range.mp hm; omega
    have h1 := Nat.choose_mul_factorial_mul_factorial hm'
    have h2 := Nat.mul_factorial_pred hn
    have h3 : n - (m + 1) = n - 1 - m := by omega
    rw [nsmul_eq_mul, h3]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have h1' : ((n - 1).choose m : ℝ) * m.factorial * (n - 1 - m).factorial =
        (n - 1).factorial := by exact_mod_cast h1
    have h2' : (n : ℝ) * (n - 1).factorial = n.factorial := by exact_mod_cast h2
    have hf : ((n - 1 - m).factorial : ℝ) ≠ 0 := by positivity
    have hg : (m.factorial : ℝ) ≠ 0 := by positivity
    have hc0 : ((n - 1).choose m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hm').ne'
    rw [← h2', ← h1']
    field_simp
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]
  field_simp

end LoopGT.PollutionShapley.IrrationalBehaviorProofProof
