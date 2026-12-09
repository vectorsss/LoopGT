module

public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper2000Over1469.Basic

/-!
# Solution `k_uniform_symmetric_upper_2000_over_1469`: counting at a level

Fix a level `t`. The high players `H` have a threshold above `t`, the low players `L` the others.
`U` holds the underloaded facilities with `c⁺ ≤ t`, `O` the overloaded ones with `c̄ > t`, and `S`
the facilities with `c̄ ≤ t < c⁺`. Every high player uses all of `U`, no low player uses a
facility of `O`, and a facility that a low player `j` uses and a high player `i` does not lies in
`S`. Since `|A_j \ A_i| = |A_i \ A_j|`, double counting over the pairs gives

* `h ∑_U (N - x) + ℓ ∑_O x ≤ h ∑_S x` (`star1`),
* `h ∑_U (N - x) ≤ ℓ ∑_U x` (`star2`).
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469

open Finset

variable {G : Game}

/-- The underloaded facilities with `c⁺ ≤ t`. -/
noncomputable def UF (A P : G.Profile) (t : ℝ) : Finset (Fin G.numFacilities) :=
  univ.filter fun f => G.load A f < G.load P f ∧ cp G A f ≤ t

/-- The overloaded facilities with `c̄ > t`. -/
noncomputable def OF (A P : G.Profile) (t : ℝ) : Finset (Fin G.numFacilities) :=
  univ.filter fun f => G.load P f < G.load A f ∧ t < cb G A f

/-- The facilities with `c̄ ≤ t < c⁺`. -/
noncomputable def SF (A : G.Profile) (t : ℝ) : Finset (Fin G.numFacilities) :=
  univ.filter fun f => cb G A f ≤ t ∧ t < cp G A f

/-- The high players, with a threshold above `t`. -/
noncomputable def HP (A : G.Profile) (t : ℝ) : Finset (Fin G.numPlayers) :=
  univ.filter fun j => t < thr G A j

/-- The low players. -/
noncomputable def LP (A : G.Profile) (t : ℝ) : Finset (Fin G.numPlayers) :=
  univ.filter fun j => ¬ t < thr G A j

theorem card_HP_add_card_LP (A : G.Profile) (t : ℝ) :
    (HP A t).card + (LP A t).card = G.numPlayers := by
  rw [HP, LP, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

theorem sum_card_inter (A : G.Profile) (T : Finset (Fin G.numFacilities)) :
    ∑ j, ((T ∩ A j).card : ℝ) = ∑ f ∈ T, (G.load A f : ℝ) := by
  have h1 : ∀ j, ((T ∩ A j).card : ℝ) = ∑ f ∈ T, if f ∈ A j then (1 : ℝ) else 0 := by
    intro j
    rw [sum_boole, filter_mem_eq_inter]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_boole]
  rfl

theorem sum_card_sdiff (A : G.Profile) (T : Finset (Fin G.numFacilities)) :
    ∑ j, ((T \ A j).card : ℝ) = ∑ f ∈ T, ((G.numPlayers : ℝ) - G.load A f) := by
  have h1 : ∀ j, ((T \ A j).card : ℝ) = T.card - (T ∩ A j).card := by
    intro j
    have := card_sdiff_add_card_inter T (A j)
    rw [eq_sub_iff_add_eq]
    exact_mod_cast this
  simp_rw [h1]
  rw [sum_sub_distrib, sum_card_inter, sum_sub_distrib, sum_const, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  ring

variable {k : ℕ} (hk : ∀ i, G.strategies i = powersetCard k univ) (hk1 : 1 ≤ k)
  {A P : G.Profile} (hA : G.IsPureNash A)
include hk hk1 hA

theorem mem_of_UF {t : ℝ} {i : Fin G.numPlayers} (hi : t < thr G A i) {f : Fin G.numFacilities}
    (hf : f ∈ UF A P t) : f ∈ A i := by
  by_contra h
  have := thr_le_cp hk hA h (nonempty_of_k hk hk1 hA.1 i)
  simp only [UF, mem_filter, mem_univ, true_and] at hf
  linarith [hf.2]

omit hk hk1 hA in
theorem not_mem_of_OF {t : ℝ} {j : Fin G.numPlayers} (hj : ¬ t < thr G A j)
    {f : Fin G.numFacilities} (hf : f ∈ OF A P t) : f ∉ A j := by
  intro h
  have := cb_le_thr h
  simp only [OF, mem_filter, mem_univ, true_and] at hf
  linarith [hf.2]

theorem mem_SF {t : ℝ} {i j : Fin G.numPlayers} (hj : ¬ t < thr G A j) (hi : t < thr G A i)
    {f : Fin G.numFacilities} (hfj : f ∈ A j) (hfi : f ∉ A i) : f ∈ SF A t := by
  have h1 := cb_le_thr hfj
  have h2 := thr_le_cp hk hA hfi (nonempty_of_k hk hk1 hA.1 i)
  simp only [SF, mem_filter, mem_univ, true_and]
  push Not at hj
  constructor <;> linarith

theorem pair {t : ℝ} {i j : Fin G.numPlayers} (hj : ¬ t < thr G A j) (hi : t < thr G A i) :
    (UF A P t \ A j).card + (A i ∩ OF A P t).card ≤ (A j ∩ SF A t).card := by
  have hdisj : Disjoint (UF A P t \ A j) (A i ∩ OF A P t) := by
    rw [disjoint_left]
    intro f h1 h2
    simp only [UF, OF, mem_sdiff, mem_inter, mem_filter, mem_univ, true_and] at h1 h2
    omega
  rw [← card_union_of_disjoint hdisj]
  calc _ ≤ (A i \ A j).card := by
        refine card_le_card (union_subset ?_ ?_)
        · intro f hf
          rw [mem_sdiff] at hf ⊢
          exact ⟨mem_of_UF hk hk1 hA hi hf.1, hf.2⟩
        · intro f hf
          rw [mem_inter] at hf
          rw [mem_sdiff]
          exact ⟨hf.1, not_mem_of_OF hj hf.2⟩
    _ = (A j \ A i).card := by
        have h1 := card_sdiff_add_card_inter (A i) (A j)
        have h2 := card_sdiff_add_card_inter (A j) (A i)
        rw [card_eq hk hA.1 i] at h1
        rw [card_eq hk hA.1 j, inter_comm] at h2
        omega
    _ ≤ _ := by
        refine card_le_card fun f hf => ?_
        rw [mem_sdiff] at hf
        exact mem_inter.2 ⟨hf.1, mem_SF hk hk1 hA hj hi hf.1 hf.2⟩

/-- `h ∑_U (N - x) + ℓ ∑_O x ≤ h ∑_S x`. -/
theorem star1 (t : ℝ) :
    ((HP A t).card : ℝ) * ∑ f ∈ UF A P t, ((G.numPlayers : ℝ) - G.load A f) +
        ((LP A t).card : ℝ) * ∑ f ∈ OF A P t, (G.load A f : ℝ) ≤
      ((HP A t).card : ℝ) * ∑ f ∈ SF A t, (G.load A f : ℝ) := by
  -- Sum `pair` over the high players `i` and the low players `j`.
  have hsum : ∑ i ∈ HP A t, ∑ j ∈ LP A t,
      (((UF A P t \ A j).card : ℝ) + (A i ∩ OF A P t).card) ≤
      ∑ i ∈ HP A t, ∑ j ∈ LP A t, ((A j ∩ SF A t).card : ℝ) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    simp only [HP, LP, mem_filter, mem_univ, true_and] at hi hj
    exact_mod_cast pair hk hk1 hA hj hi
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  rw [← mul_sum] at hsum
  -- The low players miss all of `U` that anyone misses.
  have hU : ∑ j ∈ LP A t, ((UF A P t \ A j).card : ℝ) =
      ∑ f ∈ UF A P t, ((G.numPlayers : ℝ) - G.load A f) := by
    rw [← sum_card_sdiff, ← sum_filter_add_sum_filter_not univ (fun j => t < thr G A j)]
    have : ∑ j ∈ univ.filter (fun j => t < thr G A j), ((UF A P t \ A j).card : ℝ) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      simp only [mem_filter, mem_univ, true_and] at hj
      rw [Nat.cast_eq_zero, card_eq_zero, sdiff_eq_empty_iff_subset]
      exact fun f hf => mem_of_UF hk hk1 hA hj hf
    rw [this, zero_add]
    rfl
  -- Only the high players use a facility of `O`.
  have hO : ∑ i ∈ HP A t, ((A i ∩ OF A P t).card : ℝ) = ∑ f ∈ OF A P t, (G.load A f : ℝ) := by
    rw [← sum_card_inter, ← sum_filter_add_sum_filter_not univ (fun j => t < thr G A j)]
    have : ∑ j ∈ univ.filter (fun j => ¬ t < thr G A j), ((OF A P t ∩ A j).card : ℝ) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      simp only [mem_filter, mem_univ, true_and] at hj
      rw [Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
      intro f hf
      rw [mem_inter] at hf
      exact not_mem_of_OF hj hf.1 hf.2
    rw [this, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [inter_comm]
  have hS : ∑ j ∈ LP A t, ((A j ∩ SF A t).card : ℝ) ≤ ∑ f ∈ SF A t, (G.load A f : ℝ) := by
    rw [← sum_card_inter]
    calc _ ≤ ∑ j, ((A j ∩ SF A t).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
      _ = _ := sum_congr rfl fun j _ => by rw [inter_comm]
  have hh : (0 : ℝ) ≤ (HP A t).card := Nat.cast_nonneg _
  rw [hU, hO] at hsum
  nlinarith [mul_le_mul_of_nonneg_left hS hh]

/-- `h ∑_U (N - x) ≤ ℓ ∑_U x`. -/
theorem star2 (t : ℝ) :
    ((HP A t).card : ℝ) * ∑ f ∈ UF A P t, ((G.numPlayers : ℝ) - G.load A f) ≤
      ((LP A t).card : ℝ) * ∑ f ∈ UF A P t, (G.load A f : ℝ) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun f hf => ?_
  have hx : (HP A t).card ≤ G.load A f := by
    unfold Game.load
    refine card_le_card fun j hj => ?_
    simp only [HP, mem_filter, mem_univ, true_and] at hj ⊢
    exact mem_of_UF hk hk1 hA hj hf
  have hN := card_HP_add_card_LP A t
  have hx' : ((HP A t).card : ℝ) ≤ G.load A f := by exact_mod_cast hx
  have hN' : ((HP A t).card : ℝ) + (LP A t).card = G.numPlayers := by exact_mod_cast hN
  have h0 : (0 : ℝ) ≤ (HP A t).card := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ (LP A t).card := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hx' h1]

end LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469
