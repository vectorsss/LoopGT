module

public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper2000Over1469.Credit
public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper2000Over1469.Count
public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper2000Over1469.Pieces

/-!
# Solution `k_uniform_symmetric_upper_2000_over_1469`: the layer cake below the density

At every level `t`, `e(t) ≤ D(t)` with `M` the largest threshold:

* below `M / 2` every underloaded facility still counts in full, so `e(t) ≤ ∑ (x - y) = 0`;
* from `M` on no overloaded facility counts, so `e(t) ≤ 0`;
* in between, `e(t)` is a convex combination of two bounds, `∑_U (N - x) - ∑_{S, over} (x - y)`
  and `∑_O (x - y)`, with the multipliers of `pieces`, and the counting lemmas `star1` and
  `star2` bound it by the densities.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469

open Finset

variable {G : Game}

theorem qq_nonneg (x d : ℝ) : 0 ≤ qq x d := by
  unfold qq
  nlinarith [sq_nonneg (x / 2 - d)]

theorem ind_le {a b v : ℝ} (hv : 0 ≤ v) (t : ℝ) : ind a b v t ≤ v := by
  rw [ind_apply]
  split_ifs
  · exact le_refl v
  · exact hv

theorem ind_zero (a b t : ℝ) : ind a b 0 t = 0 := by
  rw [ind_apply]
  split_ifs <;> rfl

theorem thr_nonneg (hG : G.Valid) (A : G.Profile) (j : Fin G.numPlayers) : 0 ≤ thr G A j := by
  unfold thr
  split_ifs with h
  · obtain ⟨e, he⟩ := h
    exact (cb_nonneg hG A e).trans (le_sup' (cb G A) he)
  · exact le_refl 0

theorem top_nonneg (hG : G.Valid) (A : G.Profile) : 0 ≤ top G hG A :=
  (thr_nonneg hG A ⟨0, hG.numPlayers_pos⟩).trans (thr_le_top hG A _)

theorem wO_nonneg (A P : G.Profile) (f : Fin G.numFacilities) : 0 ≤ wO A P f := by
  unfold wO
  split_ifs with h
  · have : (G.load P f : ℝ) < G.load A f := by exact_mod_cast h
    linarith
  · exact le_refl 0

theorem wU_nonneg (A P : G.Profile) (f : Fin G.numFacilities) : 0 ≤ wU A P f := by
  unfold wU
  split_ifs with h
  · have : (G.load A f : ℝ) < G.load P f := by exact_mod_cast h
    linarith
  · exact le_refl 0

theorem wO_sub_wU (A P : G.Profile) (f : Fin G.numFacilities) :
    wO A P f - wU A P f = (G.load A f : ℝ) - G.load P f := by
  unfold wO wU
  rcases lt_trichotomy (G.load P f) (G.load A f) with h | h | h
  · rw [ite_eq_left h, ite_eq_right (by omega)]
    ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), h]
    ring
  · rw [ite_eq_right (by omega), ite_eq_left h]
    ring

theorem dens_nonneg (hG : G.Valid) (A P : G.Profile) (M : ℝ) (f : Fin G.numFacilities)
    (t : ℝ) : 0 ≤ dens A P M f t := by
  have ha := hG.slope_nonneg f
  have hx : (0 : ℝ) ≤ G.load A f := Nat.cast_nonneg _
  have hcp := cp_nonneg hG A f
  unfold dens
  split_ifs with h1 h2
  · have hk := kap_nonneg_of_ov hG A P h1
    obtain ⟨w0, w1, -⟩ := wt_bounds A P h1
    refine add_nonneg (ind_nonneg' (fun _ => ?_) t) (ind_nonneg' (fun h => ?_) t)
    · exact div_nonneg (mul_nonneg w0 hk) ha
    · exact div_nonneg (mul_nonneg (by linarith) hk) (by linarith)
  · refine add_nonneg (ind_nonneg (by positivity) t) (ind_nonneg' (fun h => ?_) t)
    exact div_nonneg (mul_nonneg (by positivity) hcp) (by linarith)
  · exact ind_nonneg (by positivity) t

theorem DFun_nonneg (hG : G.Valid) (A P : G.Profile) (M t : ℝ) : 0 ≤ DFun A P M t :=
  sum_nonneg fun f _ => dens_nonneg hG A P M f t

theorem eFun_of_neg (A P : G.Profile) {t : ℝ} (ht : t < 0) : eFun A P t = 0 := by
  unfold eFun
  refine sum_eq_zero fun f _ => ?_
  rw [ind_of_lt ht, ind_of_lt ht, sub_zero]

/-- From the top threshold on, no overloaded facility counts. -/
theorem eFun_of_ge (hG : G.Valid) (A P : G.Profile) {t : ℝ} (ht : top G hG A ≤ t) :
    eFun A P t ≤ 0 := by
  unfold eFun
  refine sum_nonpos fun f _ => ?_
  have h2 := ind_nonneg (wU_nonneg A P f) (a := 0) (b := cp G A f) t
  have h1 : ind 0 (cb G A f) (wO A P f) t = 0 := by
    by_cases h : G.load P f < G.load A f
    · exact ind_of_ge ((cb_le_top_of_load hG (by omega)).trans ht)
    · unfold wO
      rw [ite_eq_right h, ind_zero]
  linarith

variable {k : ℕ} (hk : ∀ i, G.strategies i = powersetCard k univ) (hk1 : 1 ≤ k)
  (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A) (hP : G.IsProfile P)

include hk hA hP in
omit hk1 in
theorem sum_wO_sub_wU : ∑ f, (wO A P f - wU A P f) = 0 := by
  simp_rw [wO_sub_wU]
  rw [sum_sub_distrib, sum_load_eq hk hA.1 hP, sub_self]

include hk hk1 hA hP in
/-- Below half the top threshold, every underloaded facility counts in full. -/
theorem eFun_of_lt_half {t : ℝ} (ht0 : 0 ≤ t) (ht : t < top G hG A / 2) : eFun A P t ≤ 0 := by
  rw [← sum_wO_sub_wU hk hA hP]
  unfold eFun
  refine sum_le_sum fun f _ => ?_
  have h1 := ind_le (wO_nonneg A P f) (a := 0) (b := cb G A f) t
  have h2 : ind 0 (cp G A f) (wU A P f) t = wU A P f := by
    by_cases hu : G.load A f < G.load P f
    · have := top_le_two_cp hk hk1 hG hA (lt_of_lt_of_le hu (load_le P f))
      exact ind_of_mem ht0 (by linarith)
    · unfold wU
      rw [ite_eq_right hu, ind_zero]
  linarith

omit hk hk1 hG hP in
/-- Between the two ends, the term of a facility is below a convex combination of two bounds. -/
theorem term_le_mid (f : Fin G.numFacilities) {t lam : ℝ} (ht0 : 0 ≤ t) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hGv : G.Valid) :
    ind 0 (cb G A f) (wO A P f) t - ind 0 (cp G A f) (wU A P f) t ≤
      lam * (wO A P f - wU A P f +
          (if G.load A f < G.load P f ∧ cp G A f ≤ t then (G.numPlayers : ℝ) - G.load A f
            else 0) -
          (if (cb G A f ≤ t ∧ t < cp G A f) ∧ G.load P f < G.load A f then
            (G.load A f : ℝ) - G.load P f else 0)) +
        (1 - lam) * (if G.load P f < G.load A f ∧ t < cb G A f then
          (G.load A f : ℝ) - G.load P f else 0) := by
  have hy : (G.load P f : ℝ) ≤ G.numPlayers := by exact_mod_cast load_le P f
  have hcbp : cb G A f ≤ cp G A f := by rw [cp_eq]; linarith [hGv.slope_nonneg f]
  have hl2 : 0 ≤ 1 - lam := by linarith
  have e1 : ∀ b v, ind 0 b v t = if t < b then v else 0 := by
    intro b v
    rw [ind_apply]
    by_cases h : t < b <;> simp [h, ht0]
  rw [e1, e1]
  unfold wO wU
  rcases lt_trichotomy (G.load P f) (G.load A f) with h | h | h
  · have hn : ¬ G.load A f < G.load P f := by omega
    have hr : (G.load P f : ℝ) < G.load A f := by exact_mod_cast h
    rcases lt_or_ge t (cb G A f) with hc1 | hc1
    · have hc2 : t < cp G A f := lt_of_lt_of_le hc1 hcbp
      simp only [h, hn, hc1, hc2, not_le.mpr hc1, not_le.mpr hc2, and_false, and_true,
        ↓reduceIte]
      linarith
    · rcases lt_or_ge t (cp G A f) with hc2 | hc2
      · simp only [h, hn, hc2, not_lt.mpr hc1, hc1, not_le.mpr hc2, and_false, 
          and_true, ↓reduceIte]
        linarith
      · simp only [h, hn, not_lt.mpr hc1, not_lt.mpr hc2, hc1, hc2, and_false, 
          and_true, ↓reduceIte]
        nlinarith [mul_nonneg hl0 (by linarith : (0 : ℝ) ≤ G.load A f - G.load P f)]
  · have hn1 : ¬ G.load A f < G.load P f := by omega
    have hn2 : ¬ G.load P f < G.load A f := by omega
    simp only [hn1, hn2, and_false, false_and, ↓reduceIte]
    split_ifs <;> simp
  · have hn : ¬ G.load P f < G.load A f := by omega
    have hr : (G.load A f : ℝ) < G.load P f := by exact_mod_cast h
    rcases lt_or_ge t (cp G A f) with hc2 | hc2
    · simp only [h, hn, hc2, not_le.mpr hc2, and_false, false_and, and_true, ↓reduceIte]
      split_ifs <;> nlinarith [mul_nonneg hl2 (by linarith : (0 : ℝ) ≤ G.load P f - G.load A f)]
    · simp only [h, hn, hc2, not_lt.mpr hc2, and_false, false_and, and_true, ↓reduceIte]
      split_ifs <;>
        nlinarith [mul_nonneg hl0 (by linarith : (0 : ℝ) ≤ G.numPlayers - G.load P f)]

include hk hk1 hA in
/-- Between the two ends, the density of a facility is above its share of the bound. -/
theorem dens_ge_mid (f : Fin G.numFacilities) {t : ℝ} (h1 : top G hG A / 2 ≤ t)
    (h2 : t < top G hG A) :
    531 / 2000 * (if G.load A f < G.load P f ∧ cp G A f ≤ t then (G.load A f : ℝ) else 0) +
      531 / 2000 * (if (cb G A f ≤ t ∧ t < cp G A f) ∧ ¬ G.load P f < G.load A f then
        (G.load A f : ℝ) else 0) +
      (if (cb G A f ≤ t ∧ t < cp G A f) ∧ G.load P f < G.load A f then
        HH (G.load A f) ((G.load A f : ℝ) - G.load P f) else 0) +
      2 * (if G.load P f < G.load A f ∧ t < cb G A f then
        (qq (G.load A f) ((G.load A f : ℝ) - G.load P f) -
          HH (G.load A f) ((G.load A f : ℝ) - G.load P f)) / G.load A f else 0) ≤
      dens A P (top G hG A) f t := by
  set M := top G hG A with hM
  have hM0 : 0 ≤ M := top_nonneg hG A
  have ha := hG.slope_nonneg f
  have hcp := cp_eq A f
  have hx0 : (0 : ℝ) ≤ G.load A f := Nat.cast_nonneg _
  have hcbp : cb G A f ≤ cp G A f := by rw [hcp]; linarith
  unfold dens
  rcases lt_trichotomy (G.load P f) (G.load A f) with h | h | h
  · have hn : ¬ G.load A f < G.load P f := by omega
    have hkap := kap_nonneg_of_ov hG A P h
    have hkm : cb G A f * qq (G.load A f) ((G.load A f : ℝ) - G.load P f) ≤
        kap A P f * G.load A f := kap_mul_ge hG A P h
    have hxpos : (0 : ℝ) < G.load A f := by
      have : (G.load P f : ℝ) < G.load A f := by exact_mod_cast h
      linarith [(Nat.cast_nonneg (G.load P f) : (0 : ℝ) ≤ _)]
    have hQ := qq_nonneg (G.load A f) ((G.load A f : ℝ) - G.load P f)
    have hcbM : cb G A f ≤ M := cb_le_top_of_load hG (by omega)
    have hax := slope_mul_le_cb hG A f
    obtain ⟨w0, w1, wq⟩ := wt_bounds A P h
    rw [← wq]
    rcases lt_or_ge t (cb G A f) with hc1 | hc1
    · simp only [h, hn, hc1, not_le.mpr hc1, and_false, false_and, and_true, 
        ↓reduceIte, Pi.add_apply, not_true_eq_false]
      rw [ind_of_lt hc1, ind_of_mem h1 hc1]
      have hpos : 0 < cb G A f - M / 2 := by linarith
      have : 2 * ((qq (G.load A f) ((G.load A f : ℝ) - G.load P f) -
            wt A P f * qq (G.load A f) ((G.load A f : ℝ) - G.load P f)) / G.load A f) ≤
          (1 - wt A P f) * kap A P f / (cb G A f - M / 2) := by
        rw [mul_div_assoc', div_le_div_iff₀ hxpos hpos]
        have w2 : 0 ≤ 1 - wt A P f := by linarith
        have key : 2 * qq (G.load A f) ((G.load A f : ℝ) - G.load P f) * (cb G A f - M / 2) ≤
            kap A P f * G.load A f := by
          nlinarith [mul_le_mul_of_nonneg_left (by linarith : cb G A f - M / 2 ≤ cb G A f / 2) hQ]
        nlinarith [mul_le_mul_of_nonneg_left key w2]
      linarith
    · rcases lt_or_ge t (cp G A f) with hc2 | hc2
      · simp only [h, hn, hc2, not_lt.mpr hc1, hc1, not_le.mpr hc2, and_false, 
          and_true, ↓reduceIte, Pi.add_apply, not_true_eq_false]
        rw [ind_of_mem hc1 hc2, ind_of_ge hc1]
        have hapos : 0 < G.slope f := by linarith
        have hk2 : qq (G.load A f) ((G.load A f : ℝ) - G.load P f) * G.slope f ≤ kap A P f := by
          have : qq (G.load A f) ((G.load A f : ℝ) - G.load P f) * G.slope f * G.load A f ≤
              kap A P f * G.load A f := by
            nlinarith [mul_le_mul_of_nonneg_left hax hQ]
          exact le_of_mul_le_mul_right this hxpos
        have : wt A P f * qq (G.load A f) ((G.load A f : ℝ) - G.load P f) ≤
            wt A P f * kap A P f / G.slope f := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hapos).2 hk2) w0
        linarith
      · simp only [h, hn, not_lt.mpr hc1, not_lt.mpr hc2, hc1, hc2, and_false, 
          and_true, ↓reduceIte, Pi.add_apply, not_true_eq_false]
        rw [ind_of_ge hc2, ind_of_ge hc1]
        norm_num
  · have hn1 : ¬ G.load A f < G.load P f := by omega
    have hn2 : ¬ G.load P f < G.load A f := by omega
    simp only [hn1, hn2, and_false, false_and, and_true, not_false_eq_true, ↓reduceIte]
    by_cases hc : cb G A f ≤ t ∧ t < cp G A f
    · rw [ite_eq_left hc, ind_of_mem hc.1 hc.2]
      norm_num
    · rw [ite_eq_right hc]
      have := ind_nonneg (a := cb G A f) (b := cp G A f) (by positivity : (0 : ℝ) ≤
        531 / 2000 * G.load A f) t
      linarith
  · have hn : ¬ G.load P f < G.load A f := by omega
    have hN : G.load A f < G.numPlayers := lt_of_lt_of_le h (load_le P f)
    have h2cp := top_le_two_cp hk hk1 hG hA hN
    have hcp0 := cp_nonneg hG A f
    simp only [h, hn, and_false, false_and, and_true, not_false_eq_true, ↓reduceIte, Pi.add_apply]
    rcases lt_or_ge t (cb G A f) with hc1 | hc1
    · simp only [not_le.mpr hc1, not_le.mpr (lt_of_lt_of_le hc1 hcbp), false_and,
        and_false, ↓reduceIte]
      rw [ind_of_lt hc1, ind_of_lt (lt_of_lt_of_le hc1 hcbp)]
      norm_num
    · rcases lt_or_ge t (cp G A f) with hc2 | hc2
      · simp only [hc1, hc2, not_le.mpr hc2, and_true, and_false, ↓reduceIte]
        rw [ind_of_mem hc1 hc2, ind_of_lt hc2]
        norm_num
      · simp only [hc1, hc2, not_lt.mpr hc2, and_true, and_false, ↓reduceIte]
        rw [ind_of_ge hc2, ind_of_mem hc2 h2]
        have hpos : 0 < M - cp G A f := by linarith
        have : 531 / 2000 * (G.load A f : ℝ) ≤
            531 / 2000 * G.load A f * cp G A f / (M - cp G A f) := by
          rw [le_div_iff₀ hpos]
          nlinarith [mul_le_mul_of_nonneg_left (by linarith : M - cp G A f ≤ cp G A f)
            (by positivity : (0 : ℝ) ≤ 531 / 2000 * G.load A f)]
        linarith

end LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469
