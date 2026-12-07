module

public import Mathlib

/-!
# Solution `k_uniform_symmetric_upper_250_over_179`: the multipliers of each level

The argument at one cost level (`Level.lean`) combines its inequalities with multipliers
`lam` and `c` that depend on the ratio `ℓ / h` of the numbers of low and high players at that
level. This file gives them, piece by piece in `ℓ / h`, for `μ = 71/250` and `φ = 3/5`:

* `ℓ (lam - c) ≤ μ h`;
* `c x ≤ φ (μ x² - x d + d²) + lam d` for all natural numbers `1 ≤ d ≤ x`;
* `h (1 - lam) d x ≤ c ℓ x² + 2 h (1 - φ) (μ x² - x d + d²)` for all natural numbers `1 ≤ d ≤ x`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper250Over179

/-- The conditions on the multipliers `lam` and `c` of a level with `h` high and `ℓ` low
players. -/
def LevelMultipliers (h ℓ : ℕ) (lam c : ℝ) : Prop :=
  0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ c ∧ c ≤ 71 / 250 ∧
    (ℓ : ℝ) * (lam - c) ≤ 71 / 250 * h ∧
    (∀ x d : ℕ, 1 ≤ d → d ≤ x →
      c * x ≤ 3 / 5 * (71 / 250 * (x : ℝ) ^ 2 - x * d + (d : ℝ) ^ 2) + lam * d) ∧
    (∀ x d : ℕ, 1 ≤ d → d ≤ x →
      (h : ℝ) * (1 - lam) * d * x ≤
        c * ℓ * (x : ℝ) ^ 2 + 2 * h * (2 / 5) * (71 / 250 * (x : ℝ) ^ 2 - x * d + (d : ℝ) ^ 2))

/-- The second condition, from its cases with `x ≤ 2` and its real form for `x ≥ 3`. -/
theorem condA (lam c : ℝ) (h11 : c ≤ 3 / 5 * (71 / 250) + lam)
    (h21 : 2 * c ≤ 3 / 5 * (71 / 250 * 4 - 2 + 1) + lam)
    (hbig : ∀ x d : ℝ, 3 ≤ x → 1 ≤ d → d ≤ x →
      c * x ≤ 3 / 5 * (71 / 250 * x ^ 2 - x * d + d ^ 2) + lam * d) :
    ∀ x d : ℕ, 1 ≤ d → d ≤ x →
      c * x ≤ 3 / 5 * (71 / 250 * (x : ℝ) ^ 2 - x * d + (d : ℝ) ^ 2) + lam * d := by
  intro x d hd hdx
  by_cases hx : x ≤ 2
  · interval_cases x <;> interval_cases d <;> norm_num <;> linarith
  · have hx3 : 3 ≤ x := by omega
    exact hbig x d (by exact_mod_cast hx3) (by exact_mod_cast hd) (by exact_mod_cast hdx)

/-- The third condition, from its form divided by `h` with `ℓ` replaced by `r h ≤ ℓ`. -/
theorem condC (lam c r : ℝ) (hc : 0 ≤ c) (h ℓ : ℕ) (hh : 0 < h) (hlo : r * h ≤ ℓ)
    (hred : ∀ x d : ℝ, 0 ≤ d → d ≤ x →
      (1 - lam) * d * x ≤ c * r * x ^ 2 + 4 / 5 * (71 / 250 * x ^ 2 - x * d + d ^ 2)) :
    ∀ x d : ℕ, 1 ≤ d → d ≤ x →
      (h : ℝ) * (1 - lam) * d * x ≤
        c * ℓ * (x : ℝ) ^ 2 + 2 * h * (2 / 5) * (71 / 250 * (x : ℝ) ^ 2 - x * d + (d : ℝ) ^ 2) := by
  intro x d _ hdx
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key := hred x d (by positivity) (by exact_mod_cast hdx)
  have h1 := mul_le_mul_of_nonneg_left key hh'.le
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hc) (sq_nonneg (x : ℝ))
  nlinarith [h1, h2]

/-- The first condition, from `r (lam - c) ≤ μ` and `ℓ ≤ r h`. -/
theorem condB (lam c r : ℝ) (h ℓ : ℕ) (hlc : 0 ≤ lam - c) (hr : r * (lam - c) ≤ 71 / 250)
    (hhi : (ℓ : ℝ) ≤ r * h) : (ℓ : ℝ) * (lam - c) ≤ 71 / 250 * h := by
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  nlinarith [mul_le_mul_of_nonneg_right hhi hlc, mul_le_mul_of_nonneg_left hr h0]

/-- The real form of the second condition for `x ≥ 3`. With `α = 3/5 (μ - 1/4) = 51/2500` and
`β = lam/2 - c`, the gap is `3/5 (d - (x - 5 lam / 3) / 2)² + p x`, where
`p x = α x² + β x - 5 lam² / 12 = α (x - 3)² + (6 α + β) (x - 3) + p 3`. -/
theorem condA_big (lam c : ℝ) (hp3 : 0 ≤ 9 * (51 / 2500) + 3 * (lam / 2 - c) - 5 * lam ^ 2 / 12)
    (hp' : 0 ≤ 6 * (51 / 2500) + (lam / 2 - c)) :
    ∀ x d : ℝ, 3 ≤ x → 1 ≤ d → d ≤ x →
      c * x ≤ 3 / 5 * (71 / 250 * x ^ 2 - x * d + d ^ 2) + lam * d := by
  intro x d hx _ _
  nlinarith [sq_nonneg (d - (x - 5 * lam / 3) / 2), sq_nonneg (x - 3),
    mul_nonneg (sub_nonneg.2 hx) hp']

/-- The real form of the third condition, from the discriminant of the quadratic form
`4/5 d² - (4/5 + 1 - lam) x d + (c r + 4/5 μ) x²`. -/
theorem condC_red (lam c r : ℝ)
    (hdisc : (4 / 5 + 1 - lam) ^ 2 ≤ 4 * (4 / 5) * (c * r + 4 / 5 * (71 / 250))) :
    ∀ x d : ℝ, 0 ≤ d → d ≤ x →
      (1 - lam) * d * x ≤ c * r * x ^ 2 + 4 / 5 * (71 / 250 * x ^ 2 - x * d + d ^ 2) := by
  intro x d _ _
  nlinarith [sq_nonneg (8 / 5 * d - (4 / 5 + 1 - lam) * x),
    mul_nonneg (sub_nonneg.2 hdisc) (sq_nonneg x)]

/-- The multipliers for `0 ≤ ℓ / h ≤ 427/1000`. -/
theorem piece0 (h ℓ : ℕ) (hh : 0 < h) (hlo : (0 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (427 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (237 / 250 : ℝ) (71 / 250 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `427/1000 ≤ ℓ / h ≤ 77/125`. -/
theorem piece1 (h ℓ : ℕ) (hh : 0 < h) (hlo : (427 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (77 / 125 : ℝ) * h) :
    LevelMultipliers h ℓ (149 / 200 : ℝ) (71 / 250 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `77/125 ≤ ℓ / h ≤ 371/500`. -/
theorem piece2 (h ℓ : ℕ) (hh : 0 < h) (hlo : (77 / 125 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (371 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (333 / 500 : ℝ) (71 / 250 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `371/500 ≤ ℓ / h ≤ 213/250`. -/
theorem piece3 (h ℓ : ℕ) (hh : 0 < h) (hlo : (371 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (213 / 250 : ℝ) * h) :
    LevelMultipliers h ℓ (617 / 1000 : ℝ) (71 / 250 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `213/250 ≤ ℓ / h ≤ 487/500`. -/
theorem piece4 (h ℓ : ℕ) (hh : 0 < h) (hlo : (213 / 250 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (487 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (23 / 40 : ℝ) (71 / 250 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `487/500 ≤ ℓ / h ≤ 23/20`. -/
theorem piece5 (h ℓ : ℕ) (hh : 0 < h) (hlo : (487 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (23 / 20 : ℝ) * h) :
    LevelMultipliers h ℓ (5307 / 10000 : ℝ) (71 / 250 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `23/20 ≤ ℓ / h ≤ 1319/1000`. -/
theorem piece6 (h ℓ : ℕ) (hh : 0 < h) (hlo : (23 / 20 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1319 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (2433 / 5000 : ℝ) (543 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `1319/1000 ≤ ℓ / h ≤ 1469/1000`. -/
theorem piece7 (h ℓ : ℕ) (hh : 0 < h) (hlo : (1319 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1469 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (2259 / 5000 : ℝ) (1293 / 5000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `1469/1000 ≤ ℓ / h ≤ 403/250`. -/
theorem piece8 (h ℓ : ℕ) (hh : 0 < h) (hlo : (1469 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (403 / 250 : ℝ) * h) :
    LevelMultipliers h ℓ (2121 / 5000 : ℝ) (1241 / 5000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `403/250 ≤ ℓ / h ≤ 879/500`. -/
theorem piece9 (h ℓ : ℕ) (hh : 0 < h) (hlo : (403 / 250 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (879 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (1001 / 2500 : ℝ) (239 / 1000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `879/500 ≤ ℓ / h ≤ 1907/1000`. -/
theorem piece10 (h ℓ : ℕ) (hh : 0 < h) (hlo : (879 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1907 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (947 / 2500 : ℝ) (23 / 100 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `1907/1000 ≤ ℓ / h ≤ 1017/500`. -/
theorem piece11 (h ℓ : ℕ) (hh : 0 < h) (hlo : (1907 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1017 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (1801 / 5000 : ℝ) (2207 / 10000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `1017/500 ≤ ℓ / h ≤ 1073/500`. -/
theorem piece12 (h ℓ : ℕ) (hh : 0 < h) (hlo : (1017 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1073 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (216 / 625 : ℝ) (1067 / 5000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `1073/500 ≤ ℓ / h ≤ 2249/1000`. -/
theorem piece13 (h ℓ : ℕ) (hh : 0 < h) (hlo : (1073 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (2249 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (417 / 1250 : ℝ) (1037 / 5000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `2249/1000 ≤ ℓ / h ≤ 1173/500`. -/
theorem piece14 (h ℓ : ℕ) (hh : 0 < h) (hlo : (2249 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1173 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (3231 / 10000 : ℝ) (1011 / 5000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `1173/500 ≤ ℓ / h ≤ 61/25`. -/
theorem piece15 (h ℓ : ℕ) (hh : 0 < h) (hlo : (1173 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (61 / 25 : ℝ) * h) :
    LevelMultipliers h ℓ (1569 / 5000 : ℝ) (79 / 400 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `61/25 ≤ ℓ / h ≤ 507/200`. -/
theorem piece16 (h ℓ : ℕ) (hh : 0 < h) (hlo : (61 / 25 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (507 / 200 : ℝ) * h) :
    LevelMultipliers h ℓ (3051 / 10000 : ℝ) (483 / 2500 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `507/200 ≤ ℓ / h ≤ 2633/1000`. -/
theorem piece17 (h ℓ : ℕ) (hh : 0 < h) (hlo : (507 / 200 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (2633 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (371 / 1250 : ℝ) (189 / 1000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `2633/1000 ≤ ℓ / h ≤ 2737/1000`. -/
theorem piece18 (h ℓ : ℕ) (hh : 0 < h) (hlo : (2633 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (2737 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (1443 / 5000 : ℝ) (1849 / 10000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `2737/1000 ≤ ℓ / h ≤ 2851/1000`. -/
theorem piece19 (h ℓ : ℕ) (hh : 0 < h) (hlo : (2737 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (2851 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (2803 / 10000 : ℝ) (113 / 625 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `2851/1000 ≤ ℓ / h ≤ 2981/1000`. -/
theorem piece20 (h ℓ : ℕ) (hh : 0 < h) (hlo : (2851 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (2981 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (679 / 2500 : ℝ) (353 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `2981/1000 ≤ ℓ / h ≤ 627/200`. -/
theorem piece21 (h ℓ : ℕ) (hh : 0 < h) (hlo : (2981 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (627 / 200 : ℝ) * h) :
    LevelMultipliers h ℓ (2623 / 10000 : ℝ) (859 / 5000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `627/200 ≤ ℓ / h ≤ 3327/1000`. -/
theorem piece22 (h ℓ : ℕ) (hh : 0 < h) (hlo : (627 / 200 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (3327 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (1259 / 5000 : ℝ) (833 / 5000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `3327/1000 ≤ ℓ / h ≤ 1791/500`. -/
theorem piece23 (h ℓ : ℕ) (hh : 0 < h) (hlo : (3327 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1791 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (2397 / 10000 : ℝ) (321 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `1791/500 ≤ ℓ / h ≤ 3951/1000`. -/
theorem piece24 (h ℓ : ℕ) (hh : 0 < h) (hlo : (1791 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (3951 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (2249 / 10000 : ℝ) (1531 / 10000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `3951/1000 ≤ ℓ / h ≤ 911/200`. -/
theorem piece25 (h ℓ : ℕ) (hh : 0 < h) (hlo : (3951 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (911 / 200 : ℝ) * h) :
    LevelMultipliers h ℓ (2059 / 10000 : ℝ) (359 / 2500 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `911/200 ≤ ℓ / h ≤ 2891/500`. -/
theorem piece26 (h ℓ : ℕ) (hh : 0 < h) (hlo : (911 / 200 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (2891 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (897 / 5000 : ℝ) (163 / 1250 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `2891/500 ≤ ℓ / h ≤ 1238/125`. -/
theorem piece27 (h ℓ : ℕ) (hh : 0 < h) (hlo : (2891 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1238 / 125 : ℝ) * h) :
    LevelMultipliers h ℓ (13859 / 100000 : ℝ) (5497 / 50000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers for `ℓ / h ≥ 1238/125`. -/
theorem piece28 (h ℓ : ℕ) (hh : 0 < h) (hlo : (1238 / 125 : ℝ) * h ≤ ℓ) :
    LevelMultipliers h ℓ (9 / 125 : ℝ) (9 / 125 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · nlinarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ), (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  · exact condA _ _ (by norm_num) (by norm_num) (condA_big _ _ (by norm_num) (by norm_num))
  · exact condC _ _ _ (by norm_num) h ℓ hh hlo (condC_red _ _ _ (by norm_num))

/-- The multipliers of a level with `h > 0` high players and `ℓ` low players. -/
theorem pieces (h ℓ : ℕ) (hh : 0 < h) :
    ∃ lam c : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ c ∧ c ≤ 71 / 250 ∧
      (ℓ : ℝ) * (lam - c) ≤ 71 / 250 * h ∧
      (∀ x d : ℕ, 1 ≤ d → d ≤ x →
        c * x ≤ 3 / 5 * (71 / 250 * (x : ℝ) ^ 2 - x * d + (d : ℝ) ^ 2) + lam * d) ∧
      (∀ x d : ℕ, 1 ≤ d → d ≤ x →
        (h : ℝ) * (1 - lam) * d * x ≤
          c * ℓ * (x : ℝ) ^ 2 +
            2 * h * (2 / 5) * (71 / 250 * (x : ℝ) ^ 2 - x * d + (d : ℝ) ^ 2)) := by
  have h0 : (0 : ℝ) * h ≤ ℓ := by rw [zero_mul]; exact Nat.cast_nonneg ℓ
  rcases le_or_gt (ℓ : ℝ) ((427 / 1000 : ℝ) * h) with a0 | b0
  · exact ⟨_, _, piece0 h ℓ hh h0 a0⟩
  rcases le_or_gt (ℓ : ℝ) ((77 / 125 : ℝ) * h) with a1 | b1
  · exact ⟨_, _, piece1 h ℓ hh b0.le a1⟩
  rcases le_or_gt (ℓ : ℝ) ((371 / 500 : ℝ) * h) with a2 | b2
  · exact ⟨_, _, piece2 h ℓ hh b1.le a2⟩
  rcases le_or_gt (ℓ : ℝ) ((213 / 250 : ℝ) * h) with a3 | b3
  · exact ⟨_, _, piece3 h ℓ hh b2.le a3⟩
  rcases le_or_gt (ℓ : ℝ) ((487 / 500 : ℝ) * h) with a4 | b4
  · exact ⟨_, _, piece4 h ℓ hh b3.le a4⟩
  rcases le_or_gt (ℓ : ℝ) ((23 / 20 : ℝ) * h) with a5 | b5
  · exact ⟨_, _, piece5 h ℓ hh b4.le a5⟩
  rcases le_or_gt (ℓ : ℝ) ((1319 / 1000 : ℝ) * h) with a6 | b6
  · exact ⟨_, _, piece6 h ℓ hh b5.le a6⟩
  rcases le_or_gt (ℓ : ℝ) ((1469 / 1000 : ℝ) * h) with a7 | b7
  · exact ⟨_, _, piece7 h ℓ hh b6.le a7⟩
  rcases le_or_gt (ℓ : ℝ) ((403 / 250 : ℝ) * h) with a8 | b8
  · exact ⟨_, _, piece8 h ℓ hh b7.le a8⟩
  rcases le_or_gt (ℓ : ℝ) ((879 / 500 : ℝ) * h) with a9 | b9
  · exact ⟨_, _, piece9 h ℓ hh b8.le a9⟩
  rcases le_or_gt (ℓ : ℝ) ((1907 / 1000 : ℝ) * h) with a10 | b10
  · exact ⟨_, _, piece10 h ℓ hh b9.le a10⟩
  rcases le_or_gt (ℓ : ℝ) ((1017 / 500 : ℝ) * h) with a11 | b11
  · exact ⟨_, _, piece11 h ℓ hh b10.le a11⟩
  rcases le_or_gt (ℓ : ℝ) ((1073 / 500 : ℝ) * h) with a12 | b12
  · exact ⟨_, _, piece12 h ℓ hh b11.le a12⟩
  rcases le_or_gt (ℓ : ℝ) ((2249 / 1000 : ℝ) * h) with a13 | b13
  · exact ⟨_, _, piece13 h ℓ hh b12.le a13⟩
  rcases le_or_gt (ℓ : ℝ) ((1173 / 500 : ℝ) * h) with a14 | b14
  · exact ⟨_, _, piece14 h ℓ hh b13.le a14⟩
  rcases le_or_gt (ℓ : ℝ) ((61 / 25 : ℝ) * h) with a15 | b15
  · exact ⟨_, _, piece15 h ℓ hh b14.le a15⟩
  rcases le_or_gt (ℓ : ℝ) ((507 / 200 : ℝ) * h) with a16 | b16
  · exact ⟨_, _, piece16 h ℓ hh b15.le a16⟩
  rcases le_or_gt (ℓ : ℝ) ((2633 / 1000 : ℝ) * h) with a17 | b17
  · exact ⟨_, _, piece17 h ℓ hh b16.le a17⟩
  rcases le_or_gt (ℓ : ℝ) ((2737 / 1000 : ℝ) * h) with a18 | b18
  · exact ⟨_, _, piece18 h ℓ hh b17.le a18⟩
  rcases le_or_gt (ℓ : ℝ) ((2851 / 1000 : ℝ) * h) with a19 | b19
  · exact ⟨_, _, piece19 h ℓ hh b18.le a19⟩
  rcases le_or_gt (ℓ : ℝ) ((2981 / 1000 : ℝ) * h) with a20 | b20
  · exact ⟨_, _, piece20 h ℓ hh b19.le a20⟩
  rcases le_or_gt (ℓ : ℝ) ((627 / 200 : ℝ) * h) with a21 | b21
  · exact ⟨_, _, piece21 h ℓ hh b20.le a21⟩
  rcases le_or_gt (ℓ : ℝ) ((3327 / 1000 : ℝ) * h) with a22 | b22
  · exact ⟨_, _, piece22 h ℓ hh b21.le a22⟩
  rcases le_or_gt (ℓ : ℝ) ((1791 / 500 : ℝ) * h) with a23 | b23
  · exact ⟨_, _, piece23 h ℓ hh b22.le a23⟩
  rcases le_or_gt (ℓ : ℝ) ((3951 / 1000 : ℝ) * h) with a24 | b24
  · exact ⟨_, _, piece24 h ℓ hh b23.le a24⟩
  rcases le_or_gt (ℓ : ℝ) ((911 / 200 : ℝ) * h) with a25 | b25
  · exact ⟨_, _, piece25 h ℓ hh b24.le a25⟩
  rcases le_or_gt (ℓ : ℝ) ((2891 / 500 : ℝ) * h) with a26 | b26
  · exact ⟨_, _, piece26 h ℓ hh b25.le a26⟩
  rcases le_or_gt (ℓ : ℝ) ((1238 / 125 : ℝ) * h) with a27 | b27
  · exact ⟨_, _, piece27 h ℓ hh b26.le a27⟩
  exact ⟨_, _, piece28 h ℓ hh b27.le⟩

end LoopGT.AffineCongestion.KUniformSymmetricUpper250Over179
