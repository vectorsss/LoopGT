module

public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper1072741752Over793515661.Credit
public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper1072741752Over793515661.Count

/-!
# Solution `k_uniform_symmetric_upper_1072741752_over_793515661`: the bound

`rat t` is the number of players with a threshold at most `t` over the number of the others. The
count `star1` at the level `t`, weighted with `c t = min(μ, K / rat t)` and integrated over
`[M / 2, M]`, where `M` is the largest threshold, is `sum_cnt_le`. The number `Λ` is the least of
`M / 2` and the values `c⁺ - M / 2 + ∫_{c⁺}^M c + μ c⁺ / rat(c⁺)` over the underloaded facilities
with `c⁺ < M` (`exists_lam`). Summing `facility_le` over the facilities gives the bound.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661

open Finset LoopGT.AffineCongestion.Challenges.KUniformSymmetric

variable {G : Game}

/-- The number of low players over the number of high players at the level `t`. -/
noncomputable def rat (A : G.Profile) (t : ℝ) : ℝ :=
  ((G.numPlayers : ℝ) - (HP A t).card) / max ((HP A t).card : ℝ) 1

theorem card_HP_le (A : G.Profile) (t : ℝ) : ((HP A t).card : ℝ) ≤ G.numPlayers := by
  have := card_HP_add_card_LP A t
  exact_mod_cast (by omega : (HP A t).card ≤ G.numPlayers)

theorem rat_nonneg (A : G.Profile) (t : ℝ) : 0 ≤ rat A t :=
  div_nonneg (sub_nonneg.2 (card_HP_le A t)) (zero_le_one.trans (le_max_right _ _))

theorem rat_monotone (A : G.Profile) : Monotone (rat A) := by
  intro s t hst
  have h : ((HP A t).card : ℝ) ≤ (HP A s).card := by
    refine Nat.cast_le.2 (card_le_card fun j hj => ?_)
    simp only [HP, mem_filter, mem_univ, true_and] at hj ⊢
    exact hst.trans_lt hj
  unfold rat
  exact div_le_div₀ (sub_nonneg.2 (card_HP_le A t)) (by linarith)
    (zero_lt_one.trans_le (le_max_right _ _)) (max_le_max_right _ h)

theorem thr_nonneg (hG : G.Valid) (A : G.Profile) (j : Fin G.numPlayers) : 0 ≤ thr G A j := by
  unfold thr
  split_ifs with h
  · obtain ⟨e, he⟩ := h
    exact (cb_nonneg hG A e).trans (le_sup' (cb G A) he)
  · exact le_refl 0

theorem top_nonneg (hG : G.Valid) (A : G.Profile) : 0 ≤ top G hG A :=
  (thr_nonneg hG A ⟨0, hG.numPlayers_pos⟩).trans (thr_le_top hG A _)

/-- Below the top threshold there is a high player. -/
theorem card_HP_pos (hG : G.Valid) (A : G.Profile) {t : ℝ} (ht : t < top G hG A) :
    (1 : ℝ) ≤ (HP A t).card := by
  obtain ⟨i, hi⟩ := exists_top hG A
  have : 0 < (HP A t).card :=
    card_pos.2 ⟨i, by simp only [HP, mem_filter, mem_univ, true_and, hi, ht]⟩
  exact_mod_cast this

theorem rat_mul (hG : G.Valid) (A : G.Profile) {t : ℝ} (ht : t < top G hG A) :
    (HP A t).card * rat A t = (LP A t).card := by
  have h1 := card_HP_pos hG A ht
  have hN : ((HP A t).card : ℝ) + (LP A t).card = G.numPlayers := by
    exact_mod_cast card_HP_add_card_LP A t
  unfold rat
  rw [max_eq_left h1, mul_div_cancel₀ _ (by linarith)]
  linarith

/-- The term of a facility in the weighted count at the level `t`. -/
noncomputable def lev (A P : G.Profile) (f : Fin G.numFacilities) (t : ℝ) : ℝ :=
  uN A P f * (wt (rat A) t - if t < cp G A f then wt (rat A) t else 0) +
    oX A P f * (if t < cb G A f then wr (rat A) t else 0) -
    G.load A f * ((if t < cp G A f then wt (rat A) t else 0) -
      if t < cb G A f then wt (rat A) t else 0)

/-- The term `lev` is the weight times the term of the facility in `star1`, over `h`. -/
theorem lev_eq (hG : G.Valid) (A P : G.Profile) (f : Fin G.numFacilities) (t : ℝ) :
    lev A P f t = wt (rat A) t *
      ((if G.load A f < G.load P f ∧ cp G A f ≤ t then (G.numPlayers : ℝ) - G.load A f else 0) +
        rat A t * (if G.load P f < G.load A f ∧ t < cb G A f then (G.load A f : ℝ) else 0) -
        (if cb G A f ≤ t ∧ t < cp G A f then (G.load A f : ℝ) else 0)) := by
  have hzw := cb_le_cp hG A f
  unfold lev uN oX wr
  by_cases h1 : G.load A f < G.load P f <;> by_cases h2 : G.load P f < G.load A f <;>
    by_cases h3 : t < cb G A f <;> by_cases h4 : t < cp G A f <;>
    first
      | (exfalso; linarith)
      | (simp only [h1, h2, h3, h4, not_lt.mp, ← not_lt, and_self, and_true, and_false,
          not_true_eq_false, not_false_eq_true, ↓reduceIte]
         ring)

theorem integrable_lev (A P : G.Profile) {M : ℝ} (hM : 0 ≤ M) (f : Fin G.numFacilities) :
    IntervalIntegrable (lev A P f) MeasureTheory.volume (M / 2) M ∧
      ∫ t in (M / 2)..M, lev A P f t = cnt A P (rat A) M f := by
  have hr := rat_monotone A
  have i1 := integral_below hM (cp G A f) (wt_int hr)
  have i2 := integral_below hM (cb G A f) (wt_int hr)
  have i3 := integral_below hM (cb G A f) (wr_int hr)
  have i0 := wt_int hr (M / 2) M
  have j1 := (i0.sub i1.1).const_mul (uN A P f)
  have j2 := i3.1.const_mul (oX A P f)
  have j3 := (i1.1.sub i2.1).const_mul (G.load A f : ℝ)
  refine ⟨(j1.add j2).sub j3, ?_⟩
  have e : ∫ t in (M / 2)..M, lev A P f t =
      uN A P f * ((∫ t in (M / 2)..M, wt (rat A) t) -
          ∫ t in (M / 2)..(clp M (cp G A f)), wt (rat A) t) +
        oX A P f * (∫ t in (M / 2)..(clp M (cb G A f)), wr (rat A) t) -
        G.load A f * ((∫ t in (M / 2)..(clp M (cp G A f)), wt (rat A) t) -
          ∫ t in (M / 2)..(clp M (cb G A f)), wt (rat A) t) := by
    rw [← i1.2, ← i2.2, ← i3.2, ← intervalIntegral.integral_sub i0 i1.1,
      ← intervalIntegral.integral_sub i1.1 i2.1, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add j1 j2, ← intervalIntegral.integral_sub (j1.add j2) j3]
    rfl
  rw [e, intervalIntegral.integral_interval_sub_left i0 (wt_int hr _ _),
    intervalIntegral.integral_interval_sub_left (wt_int hr _ _) (wt_int hr _ _)]
  rfl

/-- The least of `M / 2` and finitely many values of the levels below `M`. -/
theorem exists_lam (hG : G.Valid) (A P : G.Profile) :
    ∃ Λ : ℝ, Λ ≤ top G hG A / 2 ∧
      (∀ f, G.load A f < G.load P f → cp G A f < top G hG A → Λ ≤ cp G A f - top G hG A / 2 +
        (∫ t in (cp G A f)..(top G hG A), wt (rat A) t) +
        mu * cp G A f * (rat A (cp G A f))⁻¹) ∧
      (Λ = top G hG A / 2 ∨ ∃ f, G.load A f < G.load P f ∧ cp G A f < top G hG A ∧
        Λ = cp G A f - top G hG A / 2 +
          (∫ t in (cp G A f)..(top G hG A), wt (rat A) t) +
          mu * cp G A f * (rat A (cp G A f))⁻¹) := by
  set M := top G hG A
  set φ : Fin G.numFacilities → ℝ := fun f => cp G A f - M / 2 +
    (∫ t in (cp G A f)..M, wt (rat A) t) + mu * cp G A f * (rat A (cp G A f))⁻¹ with hφ
  set T : Finset (Fin G.numFacilities) :=
    univ.filter fun f => G.load A f < G.load P f ∧ cp G A f < M with hT
  have hmem : ∀ f, f ∈ T ↔ G.load A f < G.load P f ∧ cp G A f < M := by simp [hT]
  rcases T.eq_empty_or_nonempty with he | hne
  · refine ⟨M / 2, le_rfl, fun f h1 h2 => ?_, Or.inl rfl⟩
    have := (hmem f).2 ⟨h1, h2⟩
    rw [he] at this
    exact absurd this (notMem_empty f)
  · obtain ⟨g, hg, hmin⟩ := T.exists_min_image φ hne
    have hg' := (hmem g).1 hg
    rcases le_total (φ g) (M / 2) with hc | hc
    · exact ⟨φ g, hc, fun f h1 h2 => hmin f ((hmem f).2 ⟨h1, h2⟩),
        Or.inr ⟨g, hg'.1, hg'.2, rfl⟩⟩
    · exact ⟨M / 2, le_rfl, fun f h1 h2 => hc.trans (hmin f ((hmem f).2 ⟨h1, h2⟩)), Or.inl rfl⟩

variable {k : ℕ} (hk : ∀ i, G.strategies i = powersetCard k univ) (hk1 : 1 ≤ k)
  (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A) (hP : G.IsProfile P)

include hk hA hP in
omit hk1 in
theorem sum_wO_sub_wU : ∑ f, (wO A P f - wU A P f) = 0 := by
  simp_rw [wO_sub_wU]
  rw [sum_sub_distrib, sum_load_eq hk hA.1 hP, sub_self]

include hk hk1 hA

/-- The weighted count at a level. -/
theorem sum_lev_le {t : ℝ} (ht : t < top G hG A) : ∑ f, lev A P f t ≤ 0 := by
  have s1 := star1 hk hk1 hA (P := P) t
  have hh := card_HP_pos hG A ht
  simp only [UF, OF, SF, sum_filter] at s1
  rw [← rat_mul hG A ht] at s1
  simp only [lev_eq hG]
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (wt_nonneg _ _) ?_
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < (HP A t).card)
  linarith

/-- The weighted count, integrated over the levels. -/
theorem sum_cnt_le : ∑ f, cnt A P (rat A) (top G hG A) f ≤ 0 := by
  have hM := top_nonneg hG A
  have hab : top G hG A / 2 ≤ top G hG A := by linarith
  have hi := fun f => integrable_lev A P hM f
  have e : ∫ t in (top G hG A / 2)..(top G hG A), ∑ f, lev A P f t =
      ∑ f, cnt A P (rat A) (top G hG A) f := by
    rw [intervalIntegral.integral_finsetSum fun f _ => (hi f).1]
    exact sum_congr rfl fun f _ => (hi f).2
  rw [← e]
  have hs : IntervalIntegrable (fun t => ∑ f, lev A P f t) MeasureTheory.volume
      (top G hG A / 2) (top G hG A) := by
    have := IntervalIntegrable.sum (μ := MeasureTheory.volume) univ
      (f := fun f => lev A P f) fun f _ => (hi f).1
    simpa [Finset.sum_fn] using this
  have := intervalIntegral.integral_mono_on_of_le_Ioo hab hs
    (intervalIntegrable_const (c := (0 : ℝ))) fun t ht => sum_lev_le hk hk1 hG hA ht.2
  simpa using this

/-- An underloaded facility with `c⁺ < M` is used by every high player at the level `c⁺`. -/
theorem sub_le_rat {f : Fin G.numFacilities} (h1 : G.load A f < G.load P f)
    (h2 : cp G A f < top G hG A) :
    (G.numPlayers : ℝ) - G.load A f ≤ rat A (cp G A f) * G.load A f := by
  have hx : (HP A (cp G A f)).card ≤ G.load A f := by
    unfold Game.load
    refine card_le_card fun j hj => ?_
    simp only [HP, mem_filter, mem_univ, true_and] at hj ⊢
    exact mem_of_UF hk hk1 hA hj (P := P) (by simp [UF, h1])
  have hx' : ((HP A (cp G A f)).card : ℝ) ≤ G.load A f := by exact_mod_cast hx
  have hN : ((HP A (cp G A f)).card : ℝ) + (LP A (cp G A f)).card = G.numPlayers := by
    exact_mod_cast card_HP_add_card_LP A (cp G A f)
  have := mul_le_mul_of_nonneg_left hx' (rat_nonneg A (cp G A f))
  have := rat_mul hG A h2
  linarith

include hP hG

/-- The bound, if every strategy has a facility. -/
theorem sumCost_le_of_pos : G.sumCost A ≤ lowerBaseline * G.sumCost P := by
  have hM := top_nonneg hG A
  obtain ⟨Λ, hΛ1, hΛ2, hΛ3⟩ := exists_lam hG A P
  have hΛ : Λ = top G hG A / 2 ∨ ∃ v, top G hG A / 2 ≤ v ∧ v ≤ top G hG A ∧ 0 < rat A v ∧
      Λ = v - top G hG A / 2 + (∫ t in v..(top G hG A), wt (rat A) t) +
        mu * v * (rat A v)⁻¹ := by
    refine hΛ3.imp_right ?_
    rintro ⟨f, h1, h2, h3⟩
    refine ⟨cp G A f, ?_, h2.le, ?_, h3⟩
    · have := top_le_two_cp hk hk1 hG hA (lt_of_lt_of_le h1 (load_le P f))
      linarith
    · have b1 := sub_le_rat hk hk1 hG hA h1 h2
      have b2 : (G.load A f : ℝ) + 1 ≤ G.numPlayers := by
        exact_mod_cast lt_of_lt_of_le h1 (load_le P f)
      have hx0 : (0 : ℝ) ≤ G.load A f := Nat.cast_nonneg _
      by_contra hn
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) hx0]
  have hsum := sum_le_sum fun f (_ : f ∈ univ) =>
    facility_le hG A P (rat_monotone A) (rat_nonneg A) hM f
      (fun hf => cb_le_top_of_load hG hf) (fun hf => top_le_two_cp hk hk1 hG hA hf)
      (fun h1 h2 => sub_le_rat hk hk1 hG hA h1 h2) hΛ1 (hΛ2 f) hΛ
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_wO_sub_wU hk hA hP, mul_zero,
    add_zero] at hsum
  have hcnt := sum_cnt_le hk hk1 hG hA (P := P)
  have hgap : G.sumCost A - G.sumCost P =
      ∑ f, (wO A P f * cb G A f - wU A P f * cp G A f) + ∑ f, (ext A P f - rem A P f) := by
    rw [G.sumCost_eq, G.sumCost_eq, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    have := gap_facility A P f
    simp only [cb] at this ⊢
    linarith
  have hkap : ∑ f, kap A P f + ∑ f, (ext A P f - rem A P f) =
      mu * ∑ f, (G.load A f : ℝ) * cb G A f := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    unfold kap; ring
  have hSA : G.sumCost A = ∑ f, (G.load A f : ℝ) * cb G A f := G.sumCost_eq A
  rw [← hSA] at hkap
  have hle : (1 - mu) * G.sumCost A ≤ G.sumCost P := by linarith
  have k := mul_le_mul_of_nonneg_left hle lowerBaseline_pos.le
  rw [← mul_assoc, mul_comm lowerBaseline, mu_mul, one_mul] at k
  exact k

omit hk1 in
/-- The price of anarchy of a symmetric `k`-uniform game is at most `lowerBaseline`. -/
theorem sumCost_le : G.sumCost A ≤ lowerBaseline * G.sumCost P := by
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · have hload : ∀ f, G.load A f = 0 := by
      intro f
      unfold Game.load
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _
      have := card_eq hk hA.1 i
      rw [h0, card_eq_zero] at this
      rw [this]
      exact notMem_empty f
    rw [G.sumCost_eq]
    simp only [hload, Nat.cast_zero, zero_mul, sum_const_zero]
    exact mul_nonneg lowerBaseline_pos.le (G.sumCost_nonneg hG P)
  · exact sumCost_le_of_pos hk hpos hG hA hP

end LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661
