module

public import Mathlib
public import LoopGT.Domains.AffineCongestion.Challenges.PavingMatroidSymmetric

/-!
# Solution `paving_matroid_symmetric_upper_11_over_5`: matroid facts

Three facts about the bases of a matroid `M` on a finite type, stated for `Finset`s:

* `mem_closure_of_not_isBase`: if exchanging `u ∈ B` for `r ∉ B` in a base `B` does not give a
  base, then `r` lies in the closure of `B \ {u}`;
* `card_le_of_subset_closure`: an independent set in the closure of `X` has at most `|X|`
  elements;
* `eq_of_not_isBase` (paving): for a base `B` and an element `w ∉ B` of the ground set, at most
  one `r ∈ B` fails to give the base `B - r + w`. Otherwise `w` would lie in the closure of
  `B` minus two elements, and a circuit with at most `r(M) - 1` elements would exist.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.PavingMatroidSymmetricUpper11Over5

open Set

variable {α : Type} {M : Matroid α}

/-- If exchanging `u ∈ B` for `r ∉ B` does not give a base, then `r` is spanned by `B \ {u}`. -/
theorem mem_closure_of_not_isBase {B : Set α} {u r : α} (hB : M.IsBase B) (hr : r ∈ M.E)
    (hrB : r ∉ B) (h : ¬ M.IsBase (insert r (B \ {u}))) : r ∈ M.closure (B \ {u}) := by
  have hI : M.Indep (B \ {u}) := hB.indep.subset sdiff_subset
  have hdep : M.Dep (insert r (B \ {u})) := by
    rw [← Matroid.not_indep_iff (insert_subset hr (sdiff_subset.trans hB.subset_ground))]
    exact fun hi => h (hB.exchange_isBase_of_indep hrB hi)
  exact (hI.insert_dep_iff.1 hdep).1

/-- An independent set in the closure of `X` has at most `|X|` elements. -/
theorem card_le_of_subset_closure {I X : Finset α} (hI : M.Indep (I : Set α))
    (hIX : (I : Set α) ⊆ M.closure (X : Set α)) : I.card ≤ X.card := by
  have h := (hI.encard_le_eRk_of_subset hIX).trans
    ((M.eRk_closure_eq (X : Set α)).le.trans (M.eRk_le_encard (X : Set α)))
  rw [encard_coe_eq_coe_finsetCard, encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

/-- In a paving matroid, for a base `B` and `w ∉ B` in the ground set, at most one `r ∈ B` fails
to give the base `B - r + w`. -/
theorem eq_of_not_isBase [DecidableEq α] (hP : Challenges.PavingMatroidSymmetric.IsPaving M)
    {B : Finset α} {w r₁ r₂ : α} (hB : M.IsBase (B : Set α)) (hw : w ∈ M.E) (hwB : w ∉ B)
    (h₁ : r₁ ∈ B) (h₂ : r₂ ∈ B) (hn₁ : ¬ M.IsBase ((insert w (B.erase r₁) : Finset α) : Set α))
    (hn₂ : ¬ M.IsBase ((insert w (B.erase r₂) : Finset α) : Set α)) : r₁ = r₂ := by
  by_contra hne
  have hwB' : w ∉ (B : Set α) := by exact_mod_cast hwB
  have c1 := mem_closure_of_not_isBase (u := r₁) hB hw hwB' (by simpa using hn₁)
  have c2 := mem_closure_of_not_isBase (u := r₂) hB hw hwB' (by simpa using hn₂)
  have hU : M.Indep (((B : Set α) \ {r₁}) ∪ ((B : Set α) \ {r₂})) :=
    hB.indep.subset (union_subset sdiff_subset sdiff_subset)
  have c : w ∈ M.closure (((B : Set α) \ {r₁}) ∩ ((B : Set α) \ {r₂})) := by
    rw [hU.closure_inter_eq_inter_closure]
    exact ⟨c1, c2⟩
  set K : Finset α := (B.erase r₁).erase r₂ with hKdef
  have hKset : ((K : Finset α) : Set α) = ((B : Set α) \ {r₁}) ∩ ((B : Set α) \ {r₂}) := by
    ext z
    simp only [hKdef, Finset.coe_erase, mem_sdiff, mem_inter_iff, mem_singleton_iff,
      Finset.mem_coe]
    tauto
  rw [← hKset] at c
  have hK : M.Indep (K : Set α) := hB.indep.subset (by
    rw [hKset]
    exact inter_subset_left.trans sdiff_subset)
  have hwK : w ∉ (K : Set α) := fun h => hwB' (by
    rw [hKset] at h
    exact h.1.1)
  have hdep : M.Dep (insert w (K : Set α)) := hK.insert_dep_iff.2 ⟨c, hwK⟩
  obtain ⟨C, hCsub, hC⟩ := hdep.exists_isCircuit_subset
  have hle := (hP C hC).trans (encard_le_encard hCsub)
  rw [← hB.encard_eq_eRank, ← Finset.coe_insert, encard_coe_eq_coe_finsetCard,
    encard_coe_eq_coe_finsetCard] at hle
  have hle' : B.card ≤ (insert w K).card := by exact_mod_cast hle
  have hc1 : (insert w K).card ≤ K.card + 1 := Finset.card_insert_le _ _
  have hc2 : K.card + 1 = (B.erase r₁).card :=
    Finset.card_erase_add_one (Finset.mem_erase.2 ⟨Ne.symm hne, h₂⟩)
  have hc3 : (B.erase r₁).card + 1 = B.card := Finset.card_erase_add_one h₁
  omega

end LoopGT.AffineCongestion.PavingMatroidSymmetricUpper11Over5
