module

public import LoopGT.Domains.AffineCongestion.Claims.PavingMatroidSymmetricUpper11Over5.Matroid
public import LoopGT.Domains.AffineCongestion.Lemmas.Basic

/-!
# Solution `paving_matroid_symmetric_upper_11_over_5`: the level inequality

Let `A` be a pure Nash equilibrium and `P` a profile of a valid symmetric paving matroid game,
with loads `x_r = n_r(A)` and `y_r = n_r(P)`, latencies `d_r = f_r(x_r)` and `d⁺_r = f_r(x_r + 1)`.
At every level `λ`, the excess `x_r - y_r > 0` of the facilities with `d_r > λ` is at most the
deficit `y_r - x_r > 0` of the facilities with `4 d⁺_r > λ` (`level`).

The proof: if some facility `u` with `x_u > y_u` has `d_u > λ` and some `v` with `y_v > x_v` has
`4 d⁺_v ≤ λ`, let `S` be the facilities of the ground set with `d⁺_r ≤ λ`. A player `h` using `u`
cannot exchange `u` for any `r ∈ S`, so `S` lies in the closure of `A_h - u`, and every base has at
most `t - 1` elements in `S`, `t` the rank. A player `j` not using `v` can exchange `v` for all but
at most one element of `A_j` (paving), so `S` holds a set `V` of `t` facilities with `2 d⁺ ≤ λ`;
each player `i` misses some `w ∈ V` and can exchange `w` for all but at most one element of `A_i`,
all of which are then in `S`. So every player has exactly `t - 1` facilities in `S`, and
`∑_{r ∈ S} y_r ≤ N (t - 1) = ∑_{r ∈ S} x_r`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.PavingMatroidSymmetricUpper11Over5

open Finset
open LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric

variable {G : Game}

/-- The latency of facility `r` at the load of `A`: `f_r(n_r(A))`. -/
noncomputable abbrev cb (G : Game) (A : G.Profile) (r : Fin G.numFacilities) : ℝ :=
  G.latency r (G.load A r)

/-- The latency of facility `r` at the load of `A` plus one: `f_r(n_r(A) + 1)`. -/
noncomputable abbrev cp (G : Game) (A : G.Profile) (r : Fin G.numFacilities) : ℝ :=
  G.latency r (G.load A r + 1)

theorem cp_eq (A : G.Profile) (r : Fin G.numFacilities) : cp G A r = cb G A r + G.slope r := by
  simp only [cp, cb, Game.latency]
  push_cast
  ring

theorem cb_nonneg (hG : G.Valid) (A : G.Profile) (r : Fin G.numFacilities) : 0 ≤ cb G A r := by
  have := hG.slope_nonneg r
  have := hG.intercept_nonneg r
  simp only [cb, Game.latency]
  positivity

theorem cb_le_cp (hG : G.Valid) (A : G.Profile) (r : Fin G.numFacilities) :
    cb G A r ≤ cp G A r := by
  rw [cp_eq]
  linarith [hG.slope_nonneg r]

theorem cp_nonneg (hG : G.Valid) (A : G.Profile) (r : Fin G.numFacilities) : 0 ≤ cp G A r :=
  (cb_nonneg hG A r).trans (cb_le_cp hG A r)

/-- On a facility in use, `f_r(x_r + 1) ≤ 2 f_r(x_r)`. -/
theorem cp_le_two_cb (hG : G.Valid) (A : G.Profile) {r : Fin G.numFacilities}
    (h : 1 ≤ G.load A r) : cp G A r ≤ 2 * cb G A r := by
  rw [cp_eq]
  have ha := hG.slope_nonneg r
  have hb := hG.intercept_nonneg r
  have hx : (1 : ℝ) ≤ G.load A r := by exact_mod_cast h
  simp only [cb, Game.latency]
  nlinarith

theorem exists_mem_of_load_pos {X : G.Profile} {r : Fin G.numFacilities} (h : 0 < G.load X r) :
    ∃ i, r ∈ X i := by
  unfold Game.load at h
  obtain ⟨i, hi⟩ := Finset.card_pos.1 h
  exact ⟨i, (Finset.mem_filter.1 hi).2⟩

theorem one_le_load {X : G.Profile} {i : Fin G.numPlayers} {r : Fin G.numFacilities}
    (h : r ∈ X i) : 1 ≤ G.load X r :=
  Finset.card_pos.2 ⟨i, by simp [h]⟩

theorem load_le (X : G.Profile) (r : Fin G.numFacilities) : G.load X r ≤ G.numPlayers := by
  unfold Game.load
  calc _ ≤ (univ : Finset (Fin G.numPlayers)).card := card_filter_le _ _
    _ = G.numPlayers := by simp

theorem exists_not_mem_of_load_lt {X : G.Profile} {r : Fin G.numFacilities}
    (h : G.load X r < G.numPlayers) : ∃ i, r ∉ X i := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have : G.load X r = G.numPlayers := by
    unfold Game.load
    rw [Finset.filter_true_of_mem (fun i _ => hc i)]
    simp
  omega

/-- Double counting: the loads summed over `S` are the sizes of the strategies within `S`. -/
theorem sum_load_eq (X : G.Profile) (S : Finset (Fin G.numFacilities)) :
    ∑ r ∈ S, G.load X r = ∑ i, (S ∩ X i).card := by
  unfold Game.load
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter]

/-- The swap condition of a pure Nash equilibrium: if player `i` may exchange `r ∈ A_i` for
`w ∉ A_i`, then `f_r(x_r) ≤ f_w(x_w + 1)`. -/
theorem cb_le_cp_of_swap {A : G.Profile} (hA : G.IsPureNash A) {i : Fin G.numPlayers}
    {r w : Fin G.numFacilities} (hr : r ∈ A i) (hw : w ∉ A i)
    (hS : insert w ((A i).erase r) ∈ G.strategies i) : cb G A r ≤ cp G A w := by
  have h := hA.2 i _ hS
  rw [G.cost_deviate, Finset.sum_insert (fun h' => hw (Finset.mem_of_mem_erase h')),
    ite_eq_right hw] at h
  have he : ∑ e ∈ (A i).erase r, (G.latency e (G.load A e) + if e ∈ A i then 0 else G.slope e) =
      ∑ e ∈ (A i).erase r, G.latency e (G.load A e) :=
    Finset.sum_congr rfl fun e he => by rw [ite_eq_left (Finset.mem_of_mem_erase he)]; ring
  rw [he] at h
  unfold Game.cost at h
  rw [← Finset.add_sum_erase _ _ hr] at h
  rw [cp_eq]
  simp only [cb]
  linarith

/-- All bases have the same size. -/
theorem card_eq_of_isBase {M : Matroid (Fin G.numFacilities)}
    {T U : Finset (Fin G.numFacilities)} (hT : M.IsBase (T : Set _))
    (hU : M.IsBase (U : Set _)) : T.card = U.card := by
  have h := hT.encard_eq_eRank.trans hU.encard_eq_eRank.symm
  rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

theorem coe_insert_erase (T : Finset (Fin G.numFacilities)) (w r : Fin G.numFacilities) :
    ((insert w (T.erase r) : Finset _) : Set (Fin G.numFacilities)) =
      insert w ((T : Set _) \ {r}) := by
  rw [Finset.coe_insert, Finset.coe_erase]

section Paving

variable {M : Matroid (Fin G.numFacilities)}
  (hM : ∀ i (T : Finset (Fin G.numFacilities)), T ∈ G.strategies i ↔ M.IsBase (T : Set _))
include hM

variable (hP : IsPaving M)
include hP

/-- In a paving matroid, a player not using `w` can exchange `w` for all but at most one of its
facilities: the facilities it can exchange number at least `|A_i| - 1`. -/
theorem card_swap (A : G.Profile) (hAp : G.IsProfile A) (i : Fin G.numPlayers)
    {w : Fin G.numFacilities} (hw : w ∈ M.E) (hwA : w ∉ A i) :
    (A i).card ≤ ((A i).filter fun r => insert w ((A i).erase r) ∈ G.strategies i).card + 1 := by
  have hB : M.IsBase ((A i : Finset _) : Set _) := (hM i _).1 (hAp i)
  have h1 := Finset.card_filter_add_card_filter_not (s := A i)
    (fun r => insert w ((A i).erase r) ∈ G.strategies i)
  have h2 : ((A i).filter fun r => ¬ insert w ((A i).erase r) ∈ G.strategies i).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    rw [Finset.mem_filter, hM] at ha hb
    exact eq_of_not_isBase hP hB hw hwA ha.1 hb.1 ha.2 hb.2
  omega

end Paving

end LoopGT.AffineCongestion.PavingMatroidSymmetricUpper11Over5
