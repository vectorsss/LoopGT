module

public import LoopGT.Domains.AffineCongestion.Claims.PavingMatroidSymmetricUpper11Over5.Count

/-!
# Solution `paving_matroid_symmetric_upper_11_over_5`: the bound

With `x_r = n_r(A)`, `y_r = n_r(P)`, `d_r = f_r(x_r)`, `d⁺_r = f_r(x_r + 1)`,
`p_r = max(x_r - y_r, 0)` and `q_r = max(y_r - x_r, 0)`:

* `level`: at every level `λ`,
  `∑_{d_r > λ} p_r ≤ ∑_{3 d⁺_r > λ} q_r + ∑_{3/2 d_r ≤ λ < d⁺_r} x_r`;
* `exchange`: integrating over `λ ≥ 0` (layer cake),
  `∑_r p_r d_r ≤ 3 ∑_r q_r d⁺_r + ∑_r x_r max(d⁺_r - 3/2 d_r, 0)`;
* `deviation`: each player deviating to its strategy in `P` gives `Sum(A) ≤ ∑_r y_r d⁺_r`;
* `facility`: facility by facility,
  `x d - 11/5 y f(y) + (y d⁺ - x d) + 2/5 (3 q d⁺ + x max(d⁺ - 3/2 d, 0) - p d) ≤ 0`.

Summing the last over the facilities and adding the two inequalities before it with the weights
`1` and `2/5` gives `Sum(A) ≤ 11/5 Sum(P)` (`sumCost_le`).
-/

@[expose] public section

namespace LoopGT.AffineCongestion.PavingMatroidSymmetricUpper11Over5

open Finset MeasureTheory
open LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric

/-- The step function `v · 1[a ≤ t < b]`. -/
noncomputable def ind (a b v : ℝ) : ℝ → ℝ := (Set.Ico a b).indicator (fun _ => v)

theorem ind_apply (a b v t : ℝ) : ind a b v t = if a ≤ t ∧ t < b then v else 0 := by
  unfold ind Set.indicator
  simp [Set.mem_Ico]

theorem integrable_ind (a b v : ℝ) : Integrable (ind a b v) := by
  unfold ind
  exact (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico

theorem integral_ind (a b v : ℝ) : ∫ t, ind a b v t = v * max (b - a) 0 := by
  unfold ind
  rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, measureReal_def,
    Real.volume_Ico, ENNReal.toReal_ofReal', mul_comm]

theorem integral_ind_of_le {a b v : ℝ} (h : a ≤ b) : ∫ t, ind a b v t = v * (b - a) := by
  rw [integral_ind, max_eq_left (by linarith)]

/-- The truncated differences of two natural numbers. -/
theorem cast_sub_sub (a b : ℕ) : ((a - b : ℕ) : ℝ) - ((b - a : ℕ) : ℝ) = (a : ℝ) - b := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    push_cast
    ring

/-- For `x ≤ y`: `(11y - 6x)(x + 1) - 11y² ≤ 0`. -/
theorem poly1 (x y : ℕ) (h : x ≤ y) :
    (11 * (y : ℝ) - 6 * x) * (x + 1) - 11 * (y : ℝ) ^ 2 ≤ 0 := by
  rcases Nat.lt_or_ge y 2 with hy | hy
  · interval_cases y <;> interval_cases x <;> norm_num
  · have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
    nlinarith [sq_nonneg (12 * (x : ℝ) - 11 * y + 6), mul_nonneg (by linarith : (0 : ℝ) ≤ y)
      (by linarith : (0 : ℝ) ≤ y - 2)]

/-- For `x ≤ y`: `(11y - 6x)(x + 1) + x(2 - x) - 11y² ≤ 0`. -/
theorem poly2 (x y : ℕ) (h : x ≤ y) :
    (11 * (y : ℝ) - 6 * x) * (x + 1) + x * (2 - x) - 11 * (y : ℝ) ^ 2 ≤ 0 := by
  rcases Nat.lt_or_ge x 2 with hx | hx
  · have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
    interval_cases x
    · rcases Nat.eq_zero_or_pos y with hy | hy
      · subst hy
        norm_num
      · have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
        push_cast
        nlinarith
    · push_cast
      nlinarith [sq_nonneg ((y : ℝ) - 1)]
  · have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have := poly1 x y h
    nlinarith

/-- For `y ≤ x`: `-2x² + 7xy + 5y - 11y² ≤ 0`. -/
theorem poly3 (x y : ℕ) (h : y ≤ x) :
    -2 * (x : ℝ) ^ 2 + 7 * x * y + 5 * y - 11 * (y : ℝ) ^ 2 ≤ 0 := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  rcases Nat.lt_or_ge y 2 with hy | hy
  · interval_cases y
    · simp only [Nat.cast_zero]
      nlinarith [sq_nonneg (x : ℝ)]
    · rcases Nat.lt_or_ge x 2 with hx | hx
      · interval_cases x
        norm_num
      · have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 2) (by linarith : (0 : ℝ) ≤ 2 * x - 3)]
  · have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
    nlinarith [sq_nonneg (4 * (x : ℝ) - 7 * y), mul_nonneg (by linarith : (0 : ℝ) ≤ y)
      (by linarith : (0 : ℝ) ≤ y - 2)]

/-- For `y ≤ x`: `-2x² + 7xy + 5y - 11y² + x(2 - x) ≤ 0`. -/
theorem poly4 (x y : ℕ) (h : y ≤ x) :
    -2 * (x : ℝ) ^ 2 + 7 * x * y + 5 * y - 11 * (y : ℝ) ^ 2 + x * (2 - x) ≤ 0 := by
  rcases Nat.lt_or_ge x 2 with hx | hx
  · interval_cases x <;> interval_cases y <;> norm_num
  · have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have := poly3 x y h
    nlinarith

/-- Facility by facility: with `d = a x + b`, `d⁺ = a (x + 1) + b`, `f(y) = a y + b`,
`x d - 11/5 y f(y) + (y d⁺ - x d) + 2/5 (3 q d⁺ + x max(d⁺ - 3/2 d, 0) - p d) ≤ 0`. -/
theorem facility (x y : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (x : ℝ) * (a * x + b) - 11 / 5 * ((y : ℝ) * (a * y + b)) +
      ((y : ℝ) * (a * (x + 1) + b) - x * (a * x + b)) +
      2 / 5 * (3 * (((y - x : ℕ) : ℝ) * (a * (x + 1) + b)) +
        (x : ℝ) * max (a * (x + 1) + b - 3 / 2 * (a * x + b)) 0 -
        ((x - y : ℕ) : ℝ) * (a * x + b)) ≤ 0 := by
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    rcases le_total (a * (x + 1) + b - 3 / 2 * (a * x + b)) 0 with hm | hm
    · rw [max_eq_right hm]
      have h1 := poly1 x y h
      push_cast
      nlinarith [mul_nonneg ha (neg_nonneg.2 h1), mul_nonneg hb hx]
    · rw [max_eq_left hm]
      have h1 := poly2 x y h
      push_cast
      nlinarith [mul_nonneg ha (neg_nonneg.2 h1), mul_nonneg hb hx]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    rcases le_total (a * (x + 1) + b - 3 / 2 * (a * x + b)) 0 with hm | hm
    · rw [max_eq_right hm]
      have h1 := poly3 x y h
      push_cast
      nlinarith [mul_nonneg ha (neg_nonneg.2 h1), mul_nonneg hb hx, mul_nonneg hb hy]
    · rw [max_eq_left hm]
      have h1 := poly4 x y h
      push_cast
      nlinarith [mul_nonneg ha (neg_nonneg.2 h1), mul_nonneg hb hx, mul_nonneg hb hy]

/-- Each player deviating to its strategy in `P`: `Sum(A) ≤ ∑_r y_r f_r(x_r + 1)`. -/
theorem deviation {G : Game} (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A)
    (hP : G.IsProfile P) : G.sumCost A ≤ ∑ r, (G.load P r : ℝ) * cp G A r := by
  calc G.sumCost A = ∑ i, G.cost A i := rfl
    _ ≤ ∑ i, ∑ e ∈ P i, G.latency e (G.load A e + 1) :=
        Finset.sum_le_sum fun i _ =>
          (hA.2 i (P i) (hP i)).trans (G.cost_deviate_le hG A i (P i))
    _ = _ := G.sum_sum_mem_eq P _

variable {G : Game} {M : Matroid (Fin G.numFacilities)}
  (hM : ∀ i (T : Finset (Fin G.numFacilities)), T ∈ G.strategies i ↔ M.IsBase (T : Set _))
  (hPav : IsPaving M) (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A)
  (hP : G.IsProfile P)
include hM hPav hG hA hP

/-- The level inequality:
`∑_{d_r > λ} p_r ≤ ∑_{3 d⁺_r > λ} q_r + ∑_{3/2 d_r ≤ λ < d⁺_r} x_r`. -/
theorem level (lam : ℝ) :
    ∑ r, (if lam < cb G A r then ((G.load A r - G.load P r : ℕ) : ℝ) else 0) ≤
      ∑ r, (if lam < 3 * cp G A r then ((G.load P r - G.load A r : ℕ) : ℝ) else 0) +
      ∑ r, (if 3 / 2 * cb G A r ≤ lam ∧ lam < cp G A r then (G.load A r : ℝ) else 0) := by
  classical
  -- `∑_r x_r = ∑_r y_r`: all bases have the same size.
  have hsum : ∑ r, ((G.load A r : ℝ) - G.load P r) = 0 := by
    have h1 := sum_load_eq A univ
    have h2 := sum_load_eq P univ
    have h3 : ∑ i, (univ ∩ A i).card = ∑ i, (univ ∩ P i).card :=
      Finset.sum_congr rfl fun i _ => by
        rw [Finset.univ_inter, Finset.univ_inter]
        exact card_eq_of_isBase ((hM i _).1 (hA.1 i)) ((hM i _).1 (hP i))
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact_mod_cast h1.trans (h3.trans h2.symm)
  have hpq := fun r => cast_sub_sub (G.load A r) (G.load P r)
  have hp0 : ∀ r, (0 : ℝ) ≤ ((G.load A r - G.load P r : ℕ) : ℝ) := fun r => Nat.cast_nonneg _
  have hq0 : ∀ r, (0 : ℝ) ≤ ((G.load P r - G.load A r : ℕ) : ℝ) := fun r => Nat.cast_nonneg _
  have hx0 : ∀ r, (0 : ℝ) ≤ (G.load A r : ℝ) := fun r => Nat.cast_nonneg _
  have hqz : ∀ r, G.load P r ≤ G.load A r → ((G.load P r - G.load A r : ℕ) : ℝ) = 0 :=
    fun r h => by rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
  have hpz : ∀ r, G.load A r ≤ G.load P r → ((G.load A r - G.load P r : ℕ) : ℝ) = 0 :=
    fun r h => by rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
  -- A facility used in `P` lies in the ground set.
  have hEP : ∀ r, G.load A r < G.load P r → r ∈ M.E := fun r h => by
    obtain ⟨k, hk⟩ := exists_mem_of_load_pos (X := P) (r := r) (by omega)
    exact ((hM k _).1 (hP k)).subset_ground (by exact_mod_cast hk)
  have hR2 : 0 ≤ ∑ r, (if 3 / 2 * cb G A r ≤ lam ∧ lam < cp G A r then (G.load A r : ℝ)
      else 0) :=
    Finset.sum_nonneg fun r _ => by split_ifs <;> linarith [hx0 r]
  rw [← sub_nonpos, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  by_cases h1 : ∃ u, G.load P u < G.load A u ∧ lam < cb G A u
  · obtain ⟨u, hu, hlu⟩ := h1
    by_cases h2 : ∃ v, G.load A v < G.load P v ∧ 3 * cp G A v ≤ lam
    · obtain ⟨v, hv, hlv⟩ := h2
      have key := sum_load_le hM hPav hG hA hP lam (by omega) hlu hv hlv
      set S := lowSet G M A lam with hS
      set T := midSet G A lam with hT
      have keyR : ∑ r ∈ S, ((G.load P r : ℝ) - G.load A r) - ∑ r ∈ T, (G.load A r : ℝ) ≤ 0 := by
        rw [Finset.sum_sub_distrib]
        have : ((∑ r ∈ S, G.load P r : ℕ) : ℝ) ≤
            ((∑ r ∈ S, G.load A r + ∑ r ∈ T, G.load A r : ℕ) : ℝ) := by exact_mod_cast key
        push_cast at this
        linarith
      calc _ ≤ ∑ r, ((((G.load A r : ℝ) - G.load P r) +
              if r ∈ S then ((G.load P r : ℝ) - G.load A r) else 0) -
              if r ∈ T then (G.load A r : ℝ) else 0) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have := hpq r
            by_cases hr : r ∈ S
            · have hr' := (mem_lowSet.1 (hS ▸ hr)).2
              have hnb : ¬ lam < cb G A r := by linarith [cb_le_cp hG A r]
              have hnT : r ∉ T := fun h' => by
                have := (mem_midSet.1 (hT ▸ h')).2
                linarith
              have hnc : ¬ (3 / 2 * cb G A r ≤ lam ∧ lam < cp G A r) := fun h' => by
                linarith [h'.2]
              rw [ite_eq_right hnb, ite_eq_left hr, ite_eq_right hnT, ite_eq_right hnc]
              split_ifs <;> linarith [hq0 r]
            · rw [ite_eq_right hr]
              by_cases hc : 3 / 2 * cb G A r ≤ lam ∧ lam < cp G A r
              · have hrT : r ∈ T := hT ▸ mem_midSet.2 hc
                have hcb := cb_nonneg hG A r
                have hcp := cp_nonneg hG A r
                have hnb : ¬ lam < cb G A r := by linarith [hc.1]
                have h3 : lam < 3 * cp G A r := by linarith [hc.2]
                rw [ite_eq_right hnb, ite_eq_left h3, ite_eq_left hc, ite_eq_left hrT]
                linarith [hp0 r]
              · have hnT : r ∉ T := fun h' => hc (mem_midSet.1 (hT ▸ h'))
                rw [ite_eq_right hc, ite_eq_right hnT]
                rcases le_or_gt (G.load P r) (G.load A r) with hle | hlt
                · rw [hqz r hle] at this ⊢
                  split_ifs <;> linarith [hp0 r]
                · have hlt' : lam < 3 * cp G A r := by
                    by_contra hc'
                    refine hr (hS ▸ mem_lowSet.2 ⟨hEP r hlt, ?_⟩)
                    linarith [cp_nonneg hG A r]
                  rw [ite_eq_left hlt']
                  split_ifs <;> linarith [hp0 r]
        _ = ∑ r, ((G.load A r : ℝ) - G.load P r) +
              ∑ r ∈ S, ((G.load P r : ℝ) - G.load A r) - ∑ r ∈ T, (G.load A r : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
              Finset.univ_inter, Finset.sum_ite_mem, Finset.univ_inter]
        _ ≤ 0 := by linarith
    · simp only [not_exists, not_and, not_le] at h2
      calc _ ≤ ∑ r, ((G.load A r : ℝ) - G.load P r) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have := hpq r
            have hm : (0 : ℝ) ≤ if 3 / 2 * cb G A r ≤ lam ∧ lam < cp G A r then
                (G.load A r : ℝ) else 0 := by split_ifs <;> linarith [hx0 r]
            rcases le_or_gt (G.load P r) (G.load A r) with hle | hlt
            · rw [hqz r hle] at this ⊢
              split_ifs at hm ⊢ <;> linarith [hp0 r]
            · rw [ite_eq_left (h2 r hlt)]
              split_ifs at hm ⊢ <;> linarith [hp0 r]
        _ = 0 := hsum
        _ ≤ 0 := le_refl 0
  · simp only [not_exists, not_and, not_lt] at h1
    refine Finset.sum_nonpos fun r _ => ?_
    have hp : lam < cb G A r → ((G.load A r - G.load P r : ℕ) : ℝ) = 0 := fun hl =>
      hpz r (not_lt.1 fun hlt => absurd (h1 r hlt) (not_le.2 hl))
    have hm : (0 : ℝ) ≤ if 3 / 2 * cb G A r ≤ lam ∧ lam < cp G A r then
        (G.load A r : ℝ) else 0 := by split_ifs <;> linarith [hx0 r]
    by_cases ha : lam < cb G A r
    · rw [ite_eq_left ha, hp ha]
      split_ifs at hm ⊢ <;> linarith [hq0 r]
    · rw [ite_eq_right ha]
      split_ifs at hm ⊢ <;> linarith [hq0 r]

/-- The exchange inequality, by the layer cake over the levels `λ ≥ 0`:
`∑_r p_r d_r ≤ 3 ∑_r q_r d⁺_r + ∑_r x_r max(d⁺_r - 3/2 d_r, 0)`. -/
theorem exchange :
    ∑ r, ((G.load A r - G.load P r : ℕ) : ℝ) * cb G A r ≤
      3 * ∑ r, ((G.load P r - G.load A r : ℕ) : ℝ) * cp G A r +
      ∑ r, (G.load A r : ℝ) * max (cp G A r - 3 / 2 * cb G A r) 0 := by
  have e1 : ∀ r, ((G.load A r - G.load P r : ℕ) : ℝ) * cb G A r =
      ∫ t, ind 0 (cb G A r) ((G.load A r - G.load P r : ℕ) : ℝ) t := fun r => by
    rw [integral_ind_of_le (cb_nonneg hG A r)]
    ring
  have e2 : ∀ r, 3 * (((G.load P r - G.load A r : ℕ) : ℝ) * cp G A r) =
      ∫ t, ind 0 (3 * cp G A r) ((G.load P r - G.load A r : ℕ) : ℝ) t := fun r => by
    rw [integral_ind_of_le (by linarith [cp_nonneg hG A r])]
    ring
  have e3 : ∀ r, (G.load A r : ℝ) * max (cp G A r - 3 / 2 * cb G A r) 0 =
      ∫ t, ind (3 / 2 * cb G A r) (cp G A r) (G.load A r : ℝ) t := fun r => by
    rw [integral_ind]
  have hI := fun (a b v : ℝ) => integrable_ind a b v
  rw [Finset.mul_sum]
  calc _ = ∑ r, ∫ t, ind 0 (cb G A r) ((G.load A r - G.load P r : ℕ) : ℝ) t :=
        Finset.sum_congr rfl fun r _ => e1 r
    _ = ∫ t, ∑ r, ind 0 (cb G A r) ((G.load A r - G.load P r : ℕ) : ℝ) t :=
        (integral_finsetSum _ fun r _ => hI _ _ _).symm
    _ ≤ ∫ t, (∑ r, ind 0 (3 * cp G A r) ((G.load P r - G.load A r : ℕ) : ℝ) t +
          ∑ r, ind (3 / 2 * cb G A r) (cp G A r) (G.load A r : ℝ) t) := by
        refine integral_mono (integrable_finsetSum _ fun r _ => hI _ _ _)
          ((integrable_finsetSum _ fun r _ => hI _ _ _).add
            (integrable_finsetSum _ fun r _ => hI _ _ _)) fun t => ?_
        simp only [ind_apply]
        by_cases ht : (0 : ℝ) ≤ t
        · simp only [ht, true_and]
          exact level hM hPav hG hA hP t
        · simp only [ht, false_and, ite_false, Finset.sum_const_zero, zero_add]
          exact Finset.sum_nonneg fun r _ => by
            split_ifs
            · exact Nat.cast_nonneg _
            · exact le_refl 0
    _ = (∑ r, ∫ t, ind 0 (3 * cp G A r) ((G.load P r - G.load A r : ℕ) : ℝ) t) +
          ∑ r, ∫ t, ind (3 / 2 * cb G A r) (cp G A r) (G.load A r : ℝ) t := by
        rw [integral_add (integrable_finsetSum _ fun r _ => hI _ _ _)
          (integrable_finsetSum _ fun r _ => hI _ _ _),
          integral_finsetSum _ fun r _ => hI _ _ _, integral_finsetSum _ fun r _ => hI _ _ _]
    _ = _ := by
        rw [Finset.sum_congr rfl fun r _ => (e2 r).symm,
          Finset.sum_congr rfl fun r _ => (e3 r).symm]

/-- The bound: `Sum(A) ≤ 11/5 Sum(P)`. -/
theorem sumCost_le : G.sumCost A ≤ 11 / 5 * G.sumCost P := by
  have h1 := deviation hG hA hP
  have h2 := exchange hM hPav hG hA hP
  have key : ∀ r, (G.load A r : ℝ) * G.latency r (G.load A r) -
      11 / 5 * ((G.load P r : ℝ) * G.latency r (G.load P r)) +
      ((G.load P r : ℝ) * G.latency r (G.load A r + 1) -
        (G.load A r : ℝ) * G.latency r (G.load A r)) +
      2 / 5 * (3 * (((G.load P r - G.load A r : ℕ) : ℝ) * G.latency r (G.load A r + 1)) +
        (G.load A r : ℝ) * max (G.latency r (G.load A r + 1) -
          3 / 2 * G.latency r (G.load A r)) 0 -
        ((G.load A r - G.load P r : ℕ) : ℝ) * G.latency r (G.load A r)) ≤ 0 := fun r => by
    have := facility (G.load A r) (G.load P r) (hG.slope_nonneg r) (hG.intercept_nonneg r)
    simp only [Game.latency]
    push_cast at this ⊢
    linarith
  have hs := Finset.sum_nonpos fun r (_ : r ∈ (univ : Finset (Fin G.numFacilities))) => key r
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  simp only [cb, cp] at h1 h2
  rw [G.sumCost_eq A] at h1
  rw [G.sumCost_eq A, G.sumCost_eq P]
  linarith

end LoopGT.AffineCongestion.PavingMatroidSymmetricUpper11Over5
