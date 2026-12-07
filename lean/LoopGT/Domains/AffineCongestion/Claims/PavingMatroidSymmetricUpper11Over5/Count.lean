module

public import LoopGT.Domains.AffineCongestion.Claims.PavingMatroidSymmetricUpper11Over5.Level

/-!
# Solution `paving_matroid_symmetric_upper_11_over_5`: the counting step

The set `S` of facilities of the ground set with `f_r(x_r + 1) ≤ λ`, the set `T` of facilities
with `3/2 f_r(x_r) ≤ λ < f_r(x_r + 1)`, and the counting inequality
`∑_{r ∈ S} y_r ≤ ∑_{r ∈ S} x_r + ∑_{r ∈ T} x_r` (`sum_load_le`), under the hypotheses of the
third case of `level` (`Bound.lean`): a facility `u` in use with `f_u(x_u) > λ` and a facility `v`
with `y_v > x_v` and `3 f_v(x_v + 1) ≤ λ`.

The facility `u` bounds every base: at most `t - 1` of its facilities lie in `S`, `t` the rank.
Every player `i` of `A` misses a facility `w` of the ground set with `f_w(x_w + 1) ≤ 2 f_v(x_v + 1)`:
`v` itself if `v ∉ A_i`; otherwise a facility that a player `j` not using `v` could exchange for
`v`, of which there are `t - 1`, all in `S`, so that not all of them lie in `A_i`. Player `i` can
exchange `w` for all but one of its facilities (paving), and each of those has
`f_r(x_r) ≤ f_w(x_w + 1) ≤ 2 f_v(x_v + 1) ≤ 2λ/3`, so it lies in `S` or in `T`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.PavingMatroidSymmetricUpper11Over5

open Finset
open LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric

variable {G : Game}

/-- The facilities of the ground set of `M` with `f_r(n_r(A) + 1) ≤ λ`. -/
noncomputable def lowSet (G : Game) (M : Matroid (Fin G.numFacilities)) (A : G.Profile)
    (lam : ℝ) : Finset (Fin G.numFacilities) := by
  classical
  exact univ.filter fun r => r ∈ M.E ∧ cp G A r ≤ lam

theorem mem_lowSet {M : Matroid (Fin G.numFacilities)} {A : G.Profile} {lam : ℝ}
    {r : Fin G.numFacilities} : r ∈ lowSet G M A lam ↔ r ∈ M.E ∧ cp G A r ≤ lam := by
  unfold lowSet
  simp

/-- The facilities with `3/2 f_r(n_r(A)) ≤ λ < f_r(n_r(A) + 1)`. -/
noncomputable def midSet (G : Game) (A : G.Profile) (lam : ℝ) : Finset (Fin G.numFacilities) := by
  classical
  exact univ.filter fun r => 3 / 2 * cb G A r ≤ lam ∧ lam < cp G A r

theorem mem_midSet {A : G.Profile} {lam : ℝ} {r : Fin G.numFacilities} :
    r ∈ midSet G A lam ↔ 3 / 2 * cb G A r ≤ lam ∧ lam < cp G A r := by
  unfold midSet
  simp

variable {M : Matroid (Fin G.numFacilities)}
  (hM : ∀ i (T : Finset (Fin G.numFacilities)), T ∈ G.strategies i ↔ M.IsBase (T : Set _))
  (hPav : IsPaving M) (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A)
  (hP : G.IsProfile P)
include hM hPav hG hA hP

/-- The counting step: if a facility `u` in use has `f_u(x_u) > λ` and a facility `v` with
`y_v > x_v` has `3 f_v(x_v + 1) ≤ λ`, then `∑_{r ∈ S} y_r ≤ ∑_{r ∈ S} x_r + ∑_{r ∈ T} x_r`. -/
theorem sum_load_le (lam : ℝ) {u v : Fin G.numFacilities} (hu : 0 < G.load A u)
    (hlu : lam < cb G A u) (hv : G.load A v < G.load P v) (hlv : 3 * cp G A v ≤ lam) :
    ∑ r ∈ lowSet G M A lam, G.load P r ≤
      ∑ r ∈ lowSet G M A lam, G.load A r + ∑ r ∈ midSet G A lam, G.load A r := by
  classical
  set S := lowSet G M A lam with hSdef
  set T := midSet G A lam with hTdef
  have hbase : ∀ i, M.IsBase ((A i : Finset _) : Set (Fin G.numFacilities)) :=
    fun i => (hM i _).1 (hA.1 i)
  have hcv := cp_nonneg hG A v
  -- A player `h` using `u`.
  obtain ⟨h, hh⟩ := exists_mem_of_load_pos (X := A) (r := u) hu
  set t := (A h).card with htdef
  -- `S` lies in the closure of `A_h - u`.
  have hcl : ∀ r ∈ S, r ∈ M.closure (((A h).erase u : Finset _) : Set (Fin G.numFacilities)) := by
    intro r hr
    rw [hSdef, mem_lowSet] at hr
    rw [Finset.coe_erase]
    by_cases hrA : r ∈ A h
    · have hru : r ≠ u := by
        rintro rfl
        linarith [cb_le_cp hG A r]
      exact M.subset_closure _ (Set.sdiff_subset.trans (hbase h).subset_ground)
        ⟨by exact_mod_cast hrA, by simpa using hru⟩
    · refine mem_closure_of_not_isBase (hbase h) hr.1 (by exact_mod_cast hrA) fun hb => ?_
      rw [← coe_insert_erase, ← hM h] at hb
      have := cb_le_cp_of_swap hA hh hrA hb
      linarith
  -- Every base has at most `t - 1` facilities in `S`.
  have hrank : ∀ T : Finset (Fin G.numFacilities), M.IsBase (T : Set _) →
      (S ∩ T).card + 1 ≤ t := by
    intro T hT
    have hle : (S ∩ T).card ≤ ((A h).erase u).card := by
      refine card_le_of_subset_closure (hT.indep.subset (by
        intro z hz
        exact (Finset.mem_inter.1 (Finset.mem_coe.1 hz)).2)) ?_
      intro z hz
      exact hcl z (Finset.mem_inter.1 (Finset.mem_coe.1 hz)).1
    have := Finset.card_erase_add_one hh
    omega
  have hcard : ∀ T : Finset (Fin G.numFacilities), M.IsBase (T : Set _) → T.card = t :=
    fun T hT => card_eq_of_isBase hT (hbase h)
  -- A player `j` not using `v`, and `v` in the ground set.
  obtain ⟨j, hj⟩ := exists_not_mem_of_load_lt (X := A) (r := v)
    (lt_of_lt_of_le hv (load_le P v))
  obtain ⟨k, hk⟩ := exists_mem_of_load_pos (X := P) (r := v) (by omega)
  have hvE : v ∈ M.E := ((hM k _).1 (hP k)).subset_ground (by exact_mod_cast hk)
  -- Exchanging `w` in `A_i` lands in facilities with `f ≤ f⁺_w` and `f⁺ ≤ 2 f⁺_w`.
  have hswap : ∀ i w, w ∉ A i → ∀ r ∈ (A i).filter
      (fun r => insert w ((A i).erase r) ∈ G.strategies i),
      r ∈ A i ∧ r ∈ M.E ∧ cb G A r ≤ cp G A w ∧ cp G A r ≤ 2 * cp G A w := by
    intro i w hw r hr
    rw [Finset.mem_filter] at hr
    have h1 := cb_le_cp_of_swap hA hr.1 hw hr.2
    have h2 := cp_le_two_cb hG A (one_le_load hr.1)
    exact ⟨hr.1, (hbase i).subset_ground (by exact_mod_cast hr.1), h1, by linarith⟩
  -- The facilities that player `j` can exchange for `v`.
  set Swj := (A j).filter (fun r => insert v ((A j).erase r) ∈ G.strategies j) with hSwj
  have hSwjc := card_swap hM hPav A hA.1 j hvE hj
  have hvSw : v ∉ Swj := fun h' => hj (Finset.mem_filter.1 h').1
  have hVcard : t ≤ (insert v Swj).card := by
    rw [Finset.card_insert_of_notMem hvSw]
    rw [← hcard _ (hbase j)]
    exact hSwjc
  have hVS : ∀ z ∈ insert v Swj, z ∈ S := fun z hz => by
    rw [hSdef, mem_lowSet]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ⟨hvE, by linarith⟩
    · obtain ⟨-, hzE, -, hzc⟩ := hswap j v hj z hz
      exact ⟨hzE, by linarith⟩
  -- Every player misses a facility `w` of the ground set with `f⁺_w ≤ 2 f⁺_v`.
  have hmiss : ∀ i, ∃ w, w ∉ A i ∧ w ∈ M.E ∧ cp G A w ≤ 2 * cp G A v := by
    intro i
    by_cases hvi : v ∈ A i
    · obtain ⟨w, hwV, hwA⟩ : ∃ w ∈ insert v Swj, w ∉ A i := by
        by_contra hc
        simp only [not_exists, not_and, not_not] at hc
        have hsub : insert v Swj ⊆ S ∩ A i := fun z hz =>
          Finset.mem_inter.2 ⟨hVS z hz, hc z hz⟩
        have := Finset.card_le_card hsub
        have := hrank (A i) (hbase i)
        omega
      rcases Finset.mem_insert.1 hwV with rfl | hw
      · exact absurd hvi hwA
      · obtain ⟨-, hwE, -, hwc⟩ := hswap j v hj w hw
        exact ⟨w, hwA, hwE, hwc⟩
    · exact ⟨v, hvi, hvE, by linarith⟩
  -- Every player has at least `t - 1` facilities in `S ∪ T`.
  have hlow : ∀ i, t ≤ (S ∩ A i).card + (T ∩ A i).card + 1 := by
    intro i
    obtain ⟨w, hwA, hwE, hwc⟩ := hmiss i
    have h1 := card_swap hM hPav A hA.1 i hwE hwA
    have hsub : (A i).filter (fun r => insert w ((A i).erase r) ∈ G.strategies i) ⊆
        (S ∩ A i) ∪ (T ∩ A i) := by
      intro z hz
      obtain ⟨hzA, hzE, hzb, -⟩ := hswap i w hwA z hz
      by_cases hzl : cp G A z ≤ lam
      · refine Finset.mem_union_left _ (Finset.mem_inter.2 ⟨?_, hzA⟩)
        rw [hSdef, mem_lowSet]
        exact ⟨hzE, hzl⟩
      · refine Finset.mem_union_right _ (Finset.mem_inter.2 ⟨?_, hzA⟩)
        rw [hTdef, mem_midSet]
        exact ⟨by linarith, lt_of_not_ge hzl⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have := hcard _ (hbase i)
    omega
  rw [sum_load_eq, sum_load_eq, sum_load_eq]
  have h1 : ∑ i, ((S ∩ P i).card + 1) ≤ ∑ _i : Fin G.numPlayers, t :=
    Finset.sum_le_sum fun i _ => hrank (P i) ((hM i _).1 (hP i))
  have h2 : ∑ _i : Fin G.numPlayers, t ≤ ∑ i, ((S ∩ A i).card + (T ∩ A i).card + 1) :=
    Finset.sum_le_sum fun i _ => hlow i
  rw [Finset.sum_add_distrib] at h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  omega

end LoopGT.AffineCongestion.PavingMatroidSymmetricUpper11Over5
