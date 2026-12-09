module

public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper2000Over1469.Level

/-!
# Solution `k_uniform_symmetric_upper_2000_over_1469`: the bound

Between half the top threshold and the top threshold, the multipliers `λ` and `c` of `pieces`
combine the two bounds on the layer cake `e(t)` with the counting lemmas `star1` and `star2` and
the conditions (A), (B) and (C) of `pieces`. With the two ends of `Level.lean`, `e(t) ≤ D(t)` at
every level, so `Sum(A) ≤ (2000/1469) Sum(P)` (`sumCost_le_of_pointwise`).
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469

open Finset

variable {G : Game}

/-- Condition (A) of `pieces`, facility by facility. -/
theorem condA_f {A P : G.Profile} {lam c t : ℝ}
    (hpA : ∀ x d : ℕ, 1 ≤ d → d ≤ x → c * x ≤ HH x d + lam * d)
    (f : Fin G.numFacilities) :
    c * (if (cb G A f ≤ t ∧ t < cp G A f) ∧ G.load P f < G.load A f then
        (G.load A f : ℝ) else 0) ≤
      (if (cb G A f ≤ t ∧ t < cp G A f) ∧ G.load P f < G.load A f then
        HH (G.load A f) ((G.load A f : ℝ) - G.load P f) else 0) +
      lam * (if (cb G A f ≤ t ∧ t < cp G A f) ∧ G.load P f < G.load A f then
        (G.load A f : ℝ) - G.load P f else 0) := by
  split_ifs with hc
  · have hlt := hc.2
    have := hpA (G.load A f) (G.load A f - G.load P f) (by omega) (by omega)
    rw [Nat.cast_sub hlt.le] at this
    linarith
  · simp

/-- Condition (C) of `pieces`, facility by facility, divided by `x`. -/
theorem condC_f {A P : G.Profile} {lam c t : ℝ} {h ℓ : ℕ}
    (hpC : ∀ x d : ℕ, 1 ≤ d → d ≤ x →
      (h : ℝ) * (1 - lam) * d * x ≤ c * ℓ * (x : ℝ) ^ 2 + 2 * h * (qq x d - HH x d))
    (f : Fin G.numFacilities) :
    (h : ℝ) * (1 - lam) * (if G.load P f < G.load A f ∧ t < cb G A f then
        (G.load A f : ℝ) - G.load P f else 0) ≤
      c * ℓ * (if G.load P f < G.load A f ∧ t < cb G A f then (G.load A f : ℝ) else 0) +
      h * 2 * (if G.load P f < G.load A f ∧ t < cb G A f then
        (qq (G.load A f) ((G.load A f : ℝ) - G.load P f) -
          HH (G.load A f) ((G.load A f : ℝ) - G.load P f)) / G.load A f else 0) := by
  split_ifs with hc
  · have hlt := hc.1
    have := hpC (G.load A f) (G.load A f - G.load P f) (by omega) (by omega)
    rw [Nat.cast_sub hlt.le] at this
    have hx : (0 : ℝ) < G.load A f := by exact_mod_cast (by omega : 0 < G.load A f)
    have e1 : (h : ℝ) * (1 - lam) * ((G.load A f : ℝ) - G.load P f) =
        (h : ℝ) * (1 - lam) * ((G.load A f : ℝ) - G.load P f) * G.load A f / G.load A f := by
      field_simp
    have e2 : c * ℓ * (G.load A f : ℝ) +
        h * 2 * ((qq (G.load A f) ((G.load A f : ℝ) - G.load P f) -
          HH (G.load A f) ((G.load A f : ℝ) - G.load P f)) / G.load A f) =
        (c * ℓ * (G.load A f : ℝ) ^ 2 +
          2 * h * (qq (G.load A f) ((G.load A f : ℝ) - G.load P f) -
            HH (G.load A f) ((G.load A f : ℝ) - G.load P f))) / G.load A f := by
      field_simp
    rw [e1, e2]
    refine div_le_div_of_nonneg_right ?_ hx.le
    linarith
  · simp

variable {k : ℕ} (hk : ∀ i, G.strategies i = powersetCard k univ) (hk1 : 1 ≤ k)
  (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A) (hP : G.IsProfile P)
include hk hk1 hG hA hP

/-- Between half the top threshold and the top threshold, `e(t) ≤ D(t)`. -/
theorem eFun_le_mid {t : ℝ} (h1 : top G hG A / 2 ≤ t) (h2 : t < top G hG A) :
    eFun A P t ≤ DFun A P (top G hG A) t := by
  have ht0 : 0 ≤ t := by linarith [top_nonneg hG A]
  obtain ⟨i0, hi0⟩ := exists_top hG A
  have hpos : 0 < (HP A t).card :=
    card_pos.2 ⟨i0, by simp only [HP, mem_filter, mem_univ, true_and, hi0, h2]⟩
  obtain ⟨lam, c, hl0, hl1, hc0, hcμ, hB, hpA, hpC⟩ :=
    pieces (HP A t).card (LP A t).card
  have hh : (0 : ℝ) < (HP A t).card := by exact_mod_cast hpos
  have hh0 := hh.le
  have hℓ0 : (0 : ℝ) ≤ (LP A t).card := Nat.cast_nonneg _
  -- The upper bound on `e(t)`.
  have hE := sum_le_sum fun f (_ : f ∈ univ) =>
    term_le_mid (A := A) (P := P) f ht0 hl0 hl1 hG
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hE
  have hsum : ∀ g₁ g₂ g₃ : Fin G.numFacilities → ℝ,
      ∑ f, (g₁ f + g₂ f - g₃ f) = ∑ f, g₁ f + ∑ f, g₂ f - ∑ f, g₃ f := by
    intro g₁ g₂ g₃
    rw [sum_sub_distrib, sum_add_distrib]
  rw [hsum, sum_wO_sub_wU hk hA hP] at hE
  -- The lower bound on `D(t)`.
  have hD := sum_le_sum fun f (_ : f ∈ univ) => dens_ge_mid hk hk1 hG hA (P := P) f h1 h2
  simp only [sum_add_distrib, ← mul_sum] at hD
  -- Conditions (A) and (C), summed.
  have hAs := sum_le_sum fun f (_ : f ∈ univ) => condA_f (A := A) (P := P) (t := t) hpA f
  simp only [sum_add_distrib, ← mul_sum] at hAs
  have hCs := sum_le_sum fun f (_ : f ∈ univ) => condC_f (A := A) (P := P) (t := t) hpC f
  simp only [sum_add_distrib, ← mul_sum] at hCs
  -- The counting lemmas.
  have s1 := star1 hk hk1 hA (P := P) t
  have s2 := star2 hk hk1 hA (P := P) t
  simp only [UF, OF, SF, sum_filter] at s1 s2
  have hsplit : ∑ f, (if cb G A f ≤ t ∧ t < cp G A f then (G.load A f : ℝ) else 0) =
      ∑ f, (if (cb G A f ≤ t ∧ t < cp G A f) ∧ G.load P f < G.load A f then
        (G.load A f : ℝ) else 0) +
      ∑ f, (if (cb G A f ≤ t ∧ t < cp G A f) ∧ ¬ G.load P f < G.load A f then
        (G.load A f : ℝ) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    by_cases hs : cb G A f ≤ t ∧ t < cp G A f <;> by_cases ho : G.load P f < G.load A f <;>
      simp [hs, ho]
  rw [hsplit] at s1
  -- Signs.
  have hSP : 0 ≤ ∑ f, (if G.load A f < G.load P f ∧ cp G A f ≤ t then
      (G.numPlayers : ℝ) - G.load A f else 0) := by
    refine sum_nonneg fun f _ => ?_
    split_ifs
    · have : (G.load A f : ℝ) ≤ G.numPlayers := by exact_mod_cast load_le A f
      linarith
    · exact le_refl 0
  have hSU : 0 ≤ ∑ f, (if G.load A f < G.load P f ∧ cp G A f ≤ t then
      (G.load A f : ℝ) else 0) :=
    sum_nonneg fun f _ => by split_ifs <;> positivity
  have hSn : 0 ≤ ∑ f, (if (cb G A f ≤ t ∧ t < cp G A f) ∧ ¬ G.load P f < G.load A f then
      (G.load A f : ℝ) else 0) :=
    sum_nonneg fun f _ => by split_ifs <;> positivity
  -- Condition (B) with `star2`.
  have key : (lam - c) * ∑ f, (if G.load A f < G.load P f ∧ cp G A f ≤ t then
      (G.numPlayers : ℝ) - G.load A f else 0) ≤
      531 / 2000 * ∑ f, (if G.load A f < G.load P f ∧ cp G A f ≤ t then
        (G.load A f : ℝ) else 0) := by
    rcases le_or_gt (lam - c) 0 with hlc | hlc
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hlc hSP]
    · rcases (Nat.eq_zero_or_pos (LP A t).card) with hl | hl
      · rw [hl, Nat.cast_zero, zero_mul] at s2
        have : ∑ f, (if G.load A f < G.load P f ∧ cp G A f ≤ t then
            (G.numPlayers : ℝ) - G.load A f else 0) = 0 := by
          nlinarith
        rw [this, mul_zero]
        positivity
      · have hl' : (0 : ℝ) < (LP A t).card := by exact_mod_cast hl
        refine le_of_mul_le_mul_left ?_ hl'
        nlinarith [mul_le_mul_of_nonneg_right hB hSP]
  have m1 := mul_le_mul_of_nonneg_left hE hh0
  have m2 := mul_le_mul_of_nonneg_left hD hh0
  have m3 := mul_le_mul_of_nonneg_left hAs hh0
  have m4 := mul_le_mul_of_nonneg_left s1 hc0
  have m5 := mul_le_mul_of_nonneg_left key hh0
  have m6 := mul_nonneg (mul_nonneg hh0 (by linarith : (0 : ℝ) ≤ 531 / 2000 - c)) hSn
  have hfin : ((HP A t).card : ℝ) * eFun A P t ≤
      ((HP A t).card : ℝ) * DFun A P (top G hG A) t := by
    unfold eFun DFun
    nlinarith
  exact le_of_mul_le_mul_left hfin hh

/-- `e(t) ≤ D(t)` at every level. -/
theorem eFun_le_DFun (t : ℝ) : eFun A P t ≤ DFun A P (top G hG A) t := by
  have hDn := DFun_nonneg hG A P (top G hG A) t
  rcases lt_or_ge t 0 with ht0 | ht0
  · rw [eFun_of_neg A P ht0]
    exact hDn
  rcases lt_or_ge t (top G hG A / 2) with h1 | h1
  · linarith [eFun_of_lt_half hk hk1 hG hA hP ht0 h1]
  rcases lt_or_ge t (top G hG A) with h2 | h2
  · exact eFun_le_mid hk hk1 hG hA hP h1 h2
  · linarith [eFun_of_ge hG A P h2]

omit hk1 in
/-- The price of anarchy of a symmetric `k`-uniform game is at most `2000/1469`. -/
theorem sumCost_le : G.sumCost A ≤ 2000 / 1469 * G.sumCost P := by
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
    have := G.sumCost_nonneg hG P
    positivity
  · exact sumCost_le_of_pointwise hG (top G hG A) (eFun_le_DFun hk hpos hG hA hP)

end LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469
