module

public import Mathlib

/-!
# Claim `minimax_shapley_shift`: the weights of the Shapley value

The Shapley weights `w(k) = (n - k)! (k - 1)! / n!` of the coalitions `K ∋ i` of size `k` sum to
`1`, and the involution `K ↦ Kᶜ ∪ {i}` on the coalitions that contain `i`, which keeps the
weight, gives the Shapley value of the cooperative game
`u(K) = |K| · Σ_{j ∉ K} m_j`: player `i` receives `(Σ_j m_j - n m_i) / 2`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley.MinimaxShapleyShift

open Finset

/-- The Shapley weight `(n - k)! (k - 1)! / n!` of a coalition `K` of `k` players among `n`. -/
noncomputable def weight (n : ℕ) (K : Finset (Fin n)) : ℝ :=
  ((n - K.card).factorial * (K.card - 1).factorial : ℝ) / (n.factorial : ℝ)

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

/-- The involution `K ↦ Kᶜ ∪ {i}`: for every `m`, the weighted sum over `K ∋ i` of
`Σ_{j ∉ K} m_j - (|K| - 1) m_i` is `(Σ_j m_j - n m_i) / 2`. -/
theorem sum_weight_shift {n : ℕ} (i : Fin n) (m : Fin n → ℝ) :
    ∑ K ∈ (univ : Finset (Finset (Fin n))).filter (fun K => i ∈ K),
        weight n K * (((∑ j, m j) - ∑ j ∈ K, m j) - ((K.card : ℝ) - 1) * m i) =
      ((∑ j, m j) - (n : ℝ) * m i) / 2 := by
  set s := (univ : Finset (Finset (Fin n))).filter (fun K => i ∈ K)
  set T := ∑ K ∈ s, weight n K * (((∑ j, m j) - ∑ j ∈ K, m j) - ((K.card : ℝ) - 1) * m i)
  have hσ : T = ∑ K ∈ s, weight n K * ((∑ j ∈ K, m j - m i) - ((n : ℝ) - K.card) * m i) := by
    apply Finset.sum_nbij' (fun K => insert i Kᶜ) (fun K => insert i Kᶜ)
    · intro K _; simp [s]
    · intro K _; simp [s]
    · intro K hK
      have hiK : i ∈ K := (mem_filter.mp hK).2
      simp only [compl_insert, compl_compl]
      exact Finset.insert_erase hiK
    · intro K hK
      have hiK : i ∈ K := (mem_filter.mp hK).2
      simp only [compl_insert, compl_compl]
      exact Finset.insert_erase hiK
    · intro K hK
      have hiK : i ∈ K := (mem_filter.mp hK).2
      have hiKc : i ∉ Kᶜ := by simp [hiK]
      have hk1 : 1 ≤ K.card := card_pos.mpr ⟨i, hiK⟩
      have hkn : K.card ≤ n := by simpa using K.card_le_univ
      have hcard : (insert i Kᶜ).card = n - K.card + 1 := by
        rw [card_insert_of_notMem hiKc, card_compl, Fintype.card_fin]
      have hw : weight n (insert i Kᶜ) = weight n K := by
        unfold weight
        rw [hcard, show n - (n - K.card + 1) = K.card - 1 by omega,
          show n - K.card + 1 - 1 = n - K.card by omega]
        ring
      have hsum : ∑ j ∈ insert i Kᶜ, m j = m i + ((∑ j, m j) - ∑ j ∈ K, m j) := by
        rw [sum_insert hiKc, ← sum_compl_add_sum K m]; ring
      rw [hw, hsum, hcard]
      push_cast [Nat.cast_sub hkn]
      ring
  have h2 : T + T = (∑ K ∈ s, weight n K) * ((∑ j, m j) - (n : ℝ) * m i) := by
    nth_rewrite 2 [hσ]
    rw [← sum_add_distrib, sum_mul]
    refine sum_congr rfl (fun K _ => ?_)
    ring
  rw [sum_weight] at h2
  linarith

end LoopGT.PollutionShapley.MinimaxShapleyShift
