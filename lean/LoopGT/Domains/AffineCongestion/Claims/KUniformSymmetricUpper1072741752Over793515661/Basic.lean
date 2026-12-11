module

public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper1072741752Over793515661
public import LoopGT.Domains.AffineCongestion.Lemmas.Basic

/-!
# Solution `k_uniform_symmetric_upper_1072741752_over_793515661`: swaps and thresholds

In a symmetric `k`-uniform game every player may exchange one facility of its strategy for one
outside it. At a pure Nash equilibrium `A` this gives the swap condition: if `e ∈ A_i` and
`f ∉ A_i`, then `f_e(n_e(A)) ≤ f_f(n_f(A) + 1)`.

The threshold `θ_j` of player `j` is the largest latency `f_e(n_e(A))` over `e ∈ A_j`; by the swap
condition every facility outside `A_j` has `f_f(n_f(A) + 1) ≥ θ_j`. With `Θ` the largest
threshold, `Θ ≤ 2 θ_j` for every `j`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661

open Finset

variable {G : Game}

/-- The latency of facility `f` at the load of `A`: `f_f(n_f(A))`. -/
noncomputable abbrev cb (G : Game) (A : G.Profile) (f : Fin G.numFacilities) : ℝ :=
  G.latency f (G.load A f)

/-- The latency of facility `f` at the load of `A` plus one: `f_f(n_f(A) + 1)`. -/
noncomputable abbrev cp (G : Game) (A : G.Profile) (f : Fin G.numFacilities) : ℝ :=
  G.latency f (G.load A f + 1)

theorem cp_eq (A : G.Profile) (f : Fin G.numFacilities) : cp G A f = cb G A f + G.slope f := by
  simp only [cp, cb, Game.latency]
  push_cast
  ring

theorem cb_nonneg (hG : G.Valid) (A : G.Profile) (f : Fin G.numFacilities) : 0 ≤ cb G A f := by
  have := hG.slope_nonneg f
  have := hG.intercept_nonneg f
  simp only [cb, Game.latency]
  positivity

theorem cp_nonneg (hG : G.Valid) (A : G.Profile) (f : Fin G.numFacilities) : 0 ≤ cp G A f := by
  rw [cp_eq]
  have := hG.slope_nonneg f
  have := cb_nonneg hG A f
  linarith

theorem slope_mul_le_cb (hG : G.Valid) (A : G.Profile) (f : Fin G.numFacilities) :
    G.slope f * G.load A f ≤ cb G A f := by
  have := hG.intercept_nonneg f
  simp only [cb, Game.latency]
  linarith

theorem load_le (A : G.Profile) (f : Fin G.numFacilities) : G.load A f ≤ G.numPlayers := by
  unfold Game.load
  calc _ ≤ (univ : Finset (Fin G.numPlayers)).card := card_filter_le _ _
    _ = G.numPlayers := by simp

/-- Double counting: the loads add up to the sizes of the strategies. -/
theorem sum_load (X : G.Profile) :
    ∑ f, (G.load X f : ℝ) = ∑ i, ((X i).card : ℝ) := by
  have := G.sum_sum_mem_eq X (fun _ => (1 : ℝ))
  simp only [mul_one, sum_const, nsmul_eq_mul] at this
  rw [← this]

section KUniform

variable {k : ℕ} (hk : ∀ i, G.strategies i = powersetCard k univ)
include hk

theorem card_eq {X : G.Profile} (hX : G.IsProfile X) (i : Fin G.numPlayers) : (X i).card = k := by
  have := hX i
  rw [hk i] at this
  exact (mem_powersetCard.1 this).2

/-- The loads of two profiles have the same sum, `N k`. -/
theorem sum_load_eq {X Y : G.Profile} (hX : G.IsProfile X) (hY : G.IsProfile Y) :
    ∑ f, (G.load X f : ℝ) = ∑ f, (G.load Y f : ℝ) := by
  rw [sum_load, sum_load]
  refine sum_congr rfl fun i _ => ?_
  rw [card_eq hk hX, card_eq hk hY]

/-- The swap condition of a pure Nash equilibrium of a `k`-uniform game. -/
theorem swap {A : G.Profile} (hA : G.IsPureNash A) {i : Fin G.numPlayers}
    {e f : Fin G.numFacilities} (he : e ∈ A i) (hf : f ∉ A i) : cb G A e ≤ cp G A f := by
  set S := insert f ((A i).erase e) with hS
  have hfe : f ∉ (A i).erase e := fun h => hf (mem_of_mem_erase h)
  have hcard : S.card = k := by
    rw [hS, card_insert_of_notMem hfe, card_erase_of_mem he, card_eq hk hA.1 i]
    have : 1 ≤ k := by
      rw [← card_eq hk hA.1 i]
      exact card_pos.2 ⟨e, he⟩
    omega
  have hSmem : S ∈ G.strategies i := by
    rw [hk i]
    exact mem_powersetCard.2 ⟨subset_univ _, hcard⟩
  have hNE := hA.2 i S hSmem
  rw [G.cost_deviate, hS, sum_insert hfe, ite_eq_right hf] at hNE
  have hrest : ∑ g ∈ (A i).erase e, (G.latency g (G.load A g) + if g ∈ A i then 0 else G.slope g)
      = ∑ g ∈ (A i).erase e, G.latency g (G.load A g) :=
    sum_congr rfl fun g hg => by rw [ite_eq_left (mem_of_mem_erase hg), add_zero]
  rw [hrest] at hNE
  have hcost : G.cost A i = G.latency e (G.load A e) +
      ∑ g ∈ (A i).erase e, G.latency g (G.load A g) := by
    unfold Game.cost
    exact (add_sum_erase _ _ he).symm
  rw [hcost] at hNE
  rw [cp_eq]
  simp only [cb] at hNE ⊢
  linarith

end KUniform

/-- The threshold of player `j`: the largest latency on its strategy (`0` if it is empty). -/
noncomputable def thr (G : Game) (A : G.Profile) (j : Fin G.numPlayers) : ℝ :=
  if h : (A j).Nonempty then (A j).sup' h (cb G A) else 0

theorem cb_le_thr {A : G.Profile} {j : Fin G.numPlayers} {e : Fin G.numFacilities}
    (he : e ∈ A j) : cb G A e ≤ thr G A j := by
  unfold thr
  rw [dite_eq_left ⟨e, he⟩]
  exact le_sup' (cb G A) he

theorem thr_le_cp {k : ℕ} (hk : ∀ i, G.strategies i = powersetCard k univ) {A : G.Profile}
    (hA : G.IsPureNash A) {j : Fin G.numPlayers} {f : Fin G.numFacilities} (hf : f ∉ A j)
    (hne : (A j).Nonempty) : thr G A j ≤ cp G A f := by
  unfold thr
  rw [dite_eq_left hne]
  obtain ⟨e, he, hmax⟩ := exists_mem_eq_sup' hne (cb G A)
  rw [hmax]
  exact swap hk hA he hf

/-- The largest threshold. -/
noncomputable def top (G : Game) (hG : G.Valid) (A : G.Profile) : ℝ :=
  (univ : Finset (Fin G.numPlayers)).sup' ⟨⟨0, hG.numPlayers_pos⟩, mem_univ _⟩ (thr G A)

theorem thr_le_top (hG : G.Valid) (A : G.Profile) (j : Fin G.numPlayers) :
    thr G A j ≤ top G hG A :=
  le_sup' (thr G A) (mem_univ j)

theorem exists_top (hG : G.Valid) (A : G.Profile) : ∃ i, thr G A i = top G hG A := by
  obtain ⟨i, -, h⟩ := exists_mem_eq_sup' (⟨⟨0, hG.numPlayers_pos⟩, mem_univ _⟩ :
    (univ : Finset (Fin G.numPlayers)).Nonempty) (thr G A)
  exact ⟨i, h.symm⟩

theorem cb_le_top (hG : G.Valid) {A : G.Profile} {f : Fin G.numFacilities} {j : Fin G.numPlayers}
    (hf : f ∈ A j) : cb G A f ≤ top G hG A :=
  (cb_le_thr hf).trans (thr_le_top hG A j)

theorem cb_le_top_of_load (hG : G.Valid) {A : G.Profile} {f : Fin G.numFacilities}
    (hf : 0 < G.load A f) : cb G A f ≤ top G hG A := by
  unfold Game.load at hf
  obtain ⟨j, hj⟩ := card_pos.1 hf
  exact cb_le_top hG (by simpa using hj)

section Half

variable {k : ℕ} (hk : ∀ i, G.strategies i = powersetCard k univ) (hk1 : 1 ≤ k)
include hk hk1

theorem nonempty_of_k {X : G.Profile} (hX : G.IsProfile X) (j : Fin G.numPlayers) :
    (X j).Nonempty := by
  rw [← card_pos, card_eq hk hX]
  omega

/-- Every threshold is at least half the largest one. -/
theorem top_le_two_thr (hG : G.Valid) {A : G.Profile} (hA : G.IsPureNash A)
    (j : Fin G.numPlayers) : top G hG A ≤ 2 * thr G A j := by
  obtain ⟨i, hi⟩ := exists_top hG A
  by_cases hsub : A j ⊆ A i
  · have heq : A j = A i := eq_of_subset_of_card_le hsub
      (by rw [card_eq hk hA.1, card_eq hk hA.1])
    have hthr : thr G A j = thr G A i := by unfold thr; rw [heq]
    rw [hthr, hi]
    have : 0 ≤ top G hG A := by
      obtain ⟨e, he⟩ := nonempty_of_k hk hk1 hA.1 i
      have := cb_le_thr he
      have := cb_nonneg hG A e
      linarith
    linarith
  · obtain ⟨g, hgj, hgi⟩ := not_subset.1 hsub
    have h1 : thr G A i ≤ cp G A g := thr_le_cp hk hA hgi (nonempty_of_k hk hk1 hA.1 i)
    have h2 : cb G A g ≤ thr G A j := cb_le_thr hgj
    have hload : 1 ≤ G.load A g := by
      unfold Game.load
      exact card_pos.2 ⟨j, by simpa using hgj⟩
    have h3 : cp G A g ≤ 2 * cb G A g := by
      rw [cp_eq]
      have := slope_mul_le_cb hG A g
      have := hG.slope_nonneg g
      have := cb_nonneg hG A g
      have hl : (1 : ℝ) ≤ G.load A g := by exact_mod_cast hload
      nlinarith
    rw [← hi]
    linarith

/-- A facility that some player leaves out has `f_f(n_f(A) + 1) ≥ Θ / 2`. -/
theorem top_le_two_cp (hG : G.Valid) {A : G.Profile} (hA : G.IsPureNash A)
    {f : Fin G.numFacilities} (hf : G.load A f < G.numPlayers) :
    top G hG A ≤ 2 * cp G A f := by
  have : ∃ j, f ∉ A j := by
    by_contra hall
    push Not at hall
    have : G.load A f = G.numPlayers := by
      unfold Game.load
      rw [filter_true_of_mem (fun j _ => hall j)]
      simp
    omega
  obtain ⟨j, hj⟩ := this
  have := thr_le_cp hk hA hj (nonempty_of_k hk hk1 hA.1 j)
  have := top_le_two_thr hk hk1 hG hA j
  linarith

end Half

end LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661
