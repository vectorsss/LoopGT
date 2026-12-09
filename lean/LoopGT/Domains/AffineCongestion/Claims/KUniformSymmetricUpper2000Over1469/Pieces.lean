module

public import Mathlib

/-!
# Solution `k_uniform_symmetric_upper_2000_over_1469`: the split weight and the multipliers

An overloaded facility with load `x` and gap `d` splits its credit with a weight that depends on
`x` and `d`: `HH x d / Q x d`, where `Q x d = μ x² - x d + d²`, `HH` is the largest of zero and
6 linear functions, and `μ = 531 / 2000`. The argument at one cost level combines its inequalities
with multipliers `lam` and `c` that depend on the ratio `ℓ / h` of the numbers of low and high
players at that level. This file gives them, piece by piece in `ℓ / h`:

* `ℓ (lam - c) ≤ μ h`;
* `c x ≤ HH x d + lam d` for all natural numbers `1 ≤ d ≤ x`;
* `h (1 - lam) d x ≤ c ℓ x² + 2 h (Q x d - HH x d)` for all natural numbers `1 ≤ d ≤ x`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469

/-- `Q(x, d) = μ x² - x d + d²`. -/
noncomputable def qq (x d : ℝ) : ℝ := 531 / 2000 * x ^ 2 - x * d + d ^ 2

/-- The numerator of the split weight. -/
noncomputable def HH (x d : ℝ) : ℝ :=
  max 0 (max ((531 / 2000) * x - (97 / 200) * d) (max ((529 / 2000) * x - (12 / 25) * d) (max ((97 / 400) * x - (17 / 40) * d) (max ((13 / 100) * x - (1 / 5) * d) (max ((1 / 40) * x - (1 / 40) * d) ((1 / 40) * x - (1 / 40) * d))))))

theorem HH_nonneg (x d : ℝ) : 0 ≤ HH x d := le_max_left _ _

/-- The condition behind (C), with `w = c r`. -/
def CondC (lam w : ℝ) : Prop :=
  ∀ x d : ℕ, 1 ≤ d → d ≤ x →
    2 * HH x d ≤ 2 * qq x d + w * (x : ℝ) ^ 2 - (1 - lam) * d * x

/-- The inequality of one linear function of `HH`. -/
def Quad (lam w a b : ℝ) : Prop :=
  ∀ x d : ℕ, 1 ≤ d → d ≤ x →
    0 ≤ 2 * (d : ℝ) ^ 2 - (3 - lam) * x * d + (2 * (531 / 2000) + w) * (x : ℝ) ^ 2 - 2 * a * x +
      2 * b * d

/-- `Quad` from its cases below `N` and a square completion from `N` on. -/
theorem quad (lam w a b : ℝ) (N : ℕ)
    (hP : 0 ≤ 2 * (531 / 2000) + w - (3 - lam) ^ 2 / 8)
    (h0 : 0 ≤ (2 * (531 / 2000) + w - (3 - lam) ^ 2 / 8) * (N : ℝ) ^ 2 +
      ((3 - lam) * b / 2 - 2 * a) * N - b ^ 2 / 2)
    (h1 : 0 ≤ 2 * (2 * (531 / 2000) + w - (3 - lam) ^ 2 / 8) * N + ((3 - lam) * b / 2 - 2 * a))
    (hs : ∀ x d : ℕ, 1 ≤ d → d ≤ x → x < N →
      0 ≤ 2 * (d : ℝ) ^ 2 - (3 - lam) * x * d + (2 * (531 / 2000) + w) * (x : ℝ) ^ 2 - 2 * a * x +
        2 * b * d) : Quad lam w a b := by
  intro x d hd hdx
  rcases lt_or_ge x N with hx | hx
  · exact hs x d hd hdx hx
  · have hx' : (0 : ℝ) ≤ (x : ℝ) - N := sub_nonneg.2 (by exact_mod_cast hx)
    nlinarith [sq_nonneg (4 * (d : ℝ) - (3 - lam) * x + 2 * b),
      mul_nonneg hP (sq_nonneg ((x : ℝ) - N)), mul_nonneg h1 hx']

theorem condC_of (lam w : ℝ) (h0 : Quad lam w 0 0)
    (h1 : Quad lam w (531 / 2000 : ℝ) (97 / 200 : ℝ))
    (h2 : Quad lam w (529 / 2000 : ℝ) (12 / 25 : ℝ))
    (h3 : Quad lam w (97 / 400 : ℝ) (17 / 40 : ℝ))
    (h4 : Quad lam w (13 / 100 : ℝ) (1 / 5 : ℝ))
    (h5 : Quad lam w (1 / 40 : ℝ) (1 / 40 : ℝ))
    (h6 : Quad lam w (1 / 40 : ℝ) (1 / 40 : ℝ))
    : CondC lam w := by
  intro x d hd hdx
  have key : HH x d ≤ (2 * qq x d + w * (x : ℝ) ^ 2 - (1 - lam) * d * x) / 2 := by
    unfold HH qq
    refine max_le ?_ ?_
    · have := h0 x d hd hdx
      linarith
    refine max_le ?_ ?_
    · have := h1 x d hd hdx
      linarith
    refine max_le ?_ ?_
    · have := h2 x d hd hdx
      linarith
    refine max_le ?_ ?_
    · have := h3 x d hd hdx
      linarith
    refine max_le ?_ ?_
    · have := h4 x d hd hdx
      linarith
    refine max_le ?_ ?_
    · have := h5 x d hd hdx
      linarith
    have := h6 x d hd hdx
    linarith
  linarith

/-- A linear function of `d` below two values at the ends of a segment of `d / x`. -/
theorem seg (c lam x d s₁ s₂ h₁ h₂ : ℝ) (hx : 0 ≤ x) (e1 : c - lam * s₁ ≤ h₁)
    (e2 : c - lam * s₂ ≤ h₂) (l : s₁ * x ≤ d) (u : d ≤ s₂ * x) :
    (s₂ - s₁) * (c * x - lam * d) ≤ (s₂ * x - d) * h₁ + (d - s₁ * x) * h₂ := by
  nlinarith [mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 u),
    mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 l)]

/-- Condition (A), from its values at the breakpoints of `d / x`. -/
theorem condA (c lam : ℝ)
    (e0 : c - lam * (0 : ℝ) ≤ (531 / 2000 : ℝ))
    (e1 : c - lam * (1 / 5 : ℝ) ≤ (337 / 2000 : ℝ))
    (e2 : c - lam * (2 / 5 : ℝ) ≤ (29 / 400 : ℝ))
    (e3 : c - lam * (1 / 2 : ℝ) ≤ (3 / 100 : ℝ))
    (e4 : c - lam * (3 / 5 : ℝ) ≤ (1 / 100 : ℝ))
    (e5 : c - lam * (4 / 5 : ℝ) ≤ (1 / 200 : ℝ))
    (e6 : c - lam * (1 : ℝ) ≤ (0 : ℝ)) :
    ∀ x d : ℕ, 1 ≤ d → d ≤ x → c * x ≤ HH x d + lam * d := by
  intro x d _ hdx
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hdx' : (d : ℝ) ≤ x := by exact_mod_cast hdx
  suffices c * x - lam * d ≤ HH x d by linarith
  unfold HH
  rcases le_or_gt (d : ℝ) ((1 / 5 : ℝ) * x) with u0 | l1
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    have := seg c lam x d _ _ _ _ hx e0 e1 (by linarith) (by linarith)
    linarith
  rcases le_or_gt (d : ℝ) ((2 / 5 : ℝ) * x) with u1 | l2
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    have := seg c lam x d _ _ _ _ hx e1 e2 (by linarith) (by linarith)
    linarith
  rcases le_or_gt (d : ℝ) ((1 / 2 : ℝ) * x) with u2 | l3
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    have := seg c lam x d _ _ _ _ hx e2 e3 (by linarith) (by linarith)
    linarith
  rcases le_or_gt (d : ℝ) ((3 / 5 : ℝ) * x) with u3 | l4
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    have := seg c lam x d _ _ _ _ hx e3 e4 (by linarith) (by linarith)
    linarith
  rcases le_or_gt (d : ℝ) ((4 / 5 : ℝ) * x) with u4 | l5
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    have := seg c lam x d _ _ _ _ hx e4 e5 (by linarith) (by linarith)
    linarith
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  have := seg c lam x d _ _ _ _ hx e5 e6 (by linarith) (by linarith)
  linarith

/-- (C) in the form with `h` and `ℓ`, from `CondC` at `w = c r` with `r h ≤ ℓ`. -/
theorem condC (lam c r : ℝ) (hc : 0 ≤ c) (h ℓ : ℕ) (hlo : r * h ≤ ℓ) (hC : CondC lam (c * r)) :
    ∀ x d : ℕ, 1 ≤ d → d ≤ x →
      (h : ℝ) * (1 - lam) * d * x ≤ c * ℓ * (x : ℝ) ^ 2 + 2 * h * (qq x d - HH x d) := by
  intro x d hd hdx
  have h1 := mul_le_mul_of_nonneg_left (hC x d hd hdx) (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hc) (sq_nonneg (x : ℝ))
  nlinarith [h1, h2]

/-- The first condition, from `r (lam - c) ≤ μ` and `ℓ ≤ r h`. -/
theorem condB (lam c r : ℝ) (h ℓ : ℕ) (hlc : 0 ≤ lam - c) (hr : r * (lam - c) ≤ 531 / 2000)
    (hhi : (ℓ : ℝ) ≤ r * h) : (ℓ : ℝ) * (lam - c) ≤ 531 / 2000 * h := by
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  nlinarith [mul_le_mul_of_nonneg_right hhi hlc, mul_le_mul_of_nonneg_left hr h0]

/-- The conditions on the multipliers `lam` and `c` of a level with `h` high and `ℓ` low
players. -/
def LevelMultipliers (h ℓ : ℕ) (lam c : ℝ) : Prop :=
  0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ c ∧ c ≤ 531 / 2000 ∧
    (ℓ : ℝ) * (lam - c) ≤ 531 / 2000 * h ∧
    (∀ x d : ℕ, 1 ≤ d → d ≤ x → c * x ≤ HH x d + lam * d) ∧
    (∀ x d : ℕ, 1 ≤ d → d ≤ x →
      (h : ℝ) * (1 - lam) * d * x ≤ c * ℓ * (x : ℝ) ^ 2 + 2 * h * (qq x d - HH x d))

/-- (C) at `lam = 1`, `c = 0`: it gives `HH ≤ Q`. -/
theorem condC_one : CondC (1 : ℝ) (0 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- (C) for piece 0. -/
theorem condC0 : CondC (499 / 500 : ℝ) (0 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 0. -/
theorem piece0 (h ℓ : ℕ) (hlo : (0 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (181 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (499 / 500 : ℝ) (53 / 200 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC0 using 1; norm_num)

/-- (C) for piece 1. -/
theorem condC1 : CondC (403 / 500 : ℝ) (96111 / 1000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 1. -/
theorem piece1 (h ℓ : ℕ) (hlo : (181 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (491 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (403 / 500 : ℝ) (531 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC1 using 1; norm_num)

/-- (C) for piece 2. -/
theorem condC2 : CondC (461 / 625 : ℝ) (260721 / 2000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 2. -/
theorem piece2 (h ℓ : ℕ) (hlo : (491 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (281 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (461 / 625 : ℝ) (531 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC2 using 1; norm_num)

/-- (C) for piece 3. -/
theorem condC3 : CondC (3499 / 5000 : ℝ) (149211 / 1000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 3. -/
theorem piece3 (h ℓ : ℕ) (hlo : (281 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (611 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (3499 / 5000 : ℝ) (531 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC3 using 1; norm_num)

/-- (C) for piece 4. -/
theorem condC4 : CondC (3369 / 5000 : ℝ) (324441 / 2000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 4. -/
theorem piece4 (h ℓ : ℕ) (hlo : (611 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (13 / 20 : ℝ) * h) :
    LevelMultipliers h ℓ (3369 / 5000 : ℝ) (531 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC4 using 1; norm_num)

/-- (C) for piece 5. -/
theorem condC5 : CondC (653 / 1000 : ℝ) (6903 / 40000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 5. -/
theorem piece5 (h ℓ : ℕ) (hlo : (13 / 20 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (137 / 200 : ℝ) * h) :
    LevelMultipliers h ℓ (653 / 1000 : ℝ) (531 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC5 using 1; norm_num)

/-- (C) for piece 6. -/
theorem condC6 : CondC (3173 / 5000 : ℝ) (72747 / 400000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 6. -/
theorem piece6 (h ℓ : ℕ) (hlo : (137 / 200 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (719 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (3173 / 5000 : ℝ) (531 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC6 using 1; norm_num)

/-- (C) for piece 7. -/
theorem condC7 : CondC (30811 / 50000 : ℝ) (381789 / 2000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 7. -/
theorem piece7 (h ℓ : ℕ) (hlo : (719 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (757 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (30811 / 50000 : ℝ) (531 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC7 using 1; norm_num)

/-- (C) for piece 8. -/
theorem condC8 : CondC (5961 / 10000 : ℝ) (401967 / 2000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 8. -/
theorem piece8 (h ℓ : ℕ) (hlo : (757 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (803 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (5961 / 10000 : ℝ) (531 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC8 using 1; norm_num)

/-- (C) for piece 9. -/
theorem condC9 : CondC (5717 / 10000 : ℝ) (426393 / 2000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 9. -/
theorem piece9 (h ℓ : ℕ) (hlo : (803 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (867 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (5717 / 10000 : ℝ) (531 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC9 using 1; norm_num)

/-- (C) for piece 10. -/
theorem condC10 : CondC (26903 / 50000 : ℝ) (460377 / 2000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 6 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 6 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 6 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 10. -/
theorem piece10 (h ℓ : ℕ) (hlo : (867 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (487 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (26903 / 50000 : ℝ) (531 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC10 using 1; norm_num)

/-- (C) for piece 11. -/
theorem condC11 : CondC (49069 / 100000 : ℝ) (258597 / 1000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 6 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 8 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 8 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 11. -/
theorem piece11 (h ℓ : ℕ) (hlo : (487 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1179 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (49069 / 100000 : ℝ) (531 / 2000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC11 using 1; norm_num)

/-- (C) for piece 12. -/
theorem condC12 : CondC (879 / 2000 : ℝ) (2927457 / 10000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 5 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 5 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 12. -/
theorem piece12 (h ℓ : ℕ) (hlo : (1179 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (347 / 250 : ℝ) * h) :
    LevelMultipliers h ℓ (879 / 2000 : ℝ) (2483 / 10000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC12 using 1; norm_num)

/-- (C) for piece 13. -/
theorem condC13 : CondC (39987 / 100000 : ℝ) (7978571 / 25000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 13. -/
theorem piece13 (h ℓ : ℕ) (hlo : (347 / 250 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (781 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (39987 / 100000 : ℝ) (22993 / 100000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC13 using 1; norm_num)

/-- (C) for piece 14. -/
theorem condC14 : CondC (1861 / 5000 : ℝ) (1687741 / 5000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 14. -/
theorem piece14 (h ℓ : ℕ) (hlo : (781 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (17 / 10 : ℝ) * h) :
    LevelMultipliers h ℓ (1861 / 5000 : ℝ) (2161 / 10000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC14 using 1; norm_num)

/-- (C) for piece 15. -/
theorem condC15 : CondC (17627 / 50000 : ℝ) (350659 / 1000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 15. -/
theorem piece15 (h ℓ : ℕ) (hlo : (17 / 10 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (363 / 200 : ℝ) * h) :
    LevelMultipliers h ℓ (17627 / 50000 : ℝ) (20627 / 100000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC15 using 1; norm_num)

/-- (C) for piece 16. -/
theorem condC16 : CondC (27 / 80 : ℝ) (57717 / 160000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 16. -/
theorem piece16 (h ℓ : ℕ) (hlo : (363 / 200 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1913 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (27 / 80 : ℝ) (159 / 800 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC16 using 1; norm_num)

/-- (C) for piece 17. -/
theorem condC17 : CondC (8137 / 25000 : ℝ) (18435581 / 50000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 17. -/
theorem piece17 (h ℓ : ℕ) (hlo : (1913 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (2 : ℝ) * h) :
    LevelMultipliers h ℓ (8137 / 25000 : ℝ) (9637 / 50000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC17 using 1; norm_num)

/-- (C) for piece 18. -/
theorem condC18 : CondC (1577 / 5000 : ℝ) (1877 / 5000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 18. -/
theorem piece18 (h ℓ : ℕ) (hlo : (2 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (2079 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (1577 / 5000 : ℝ) (1877 / 10000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC18 using 1; norm_num)

/-- (C) for piece 19. -/
theorem condC19 : CondC (1917 / 6250 : ℝ) (1191267 / 3125000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 3 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 19. -/
theorem piece19 (h ℓ : ℕ) (hlo : (2079 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (269 / 125 : ℝ) * h) :
    LevelMultipliers h ℓ (1917 / 6250 : ℝ) (573 / 3125 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC19 using 1; norm_num)

/-- (C) for piece 20. -/
theorem condC20 : CondC (5981 / 20000 : ℝ) (150909 / 390625 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 20. -/
theorem piece20 (h ℓ : ℕ) (hlo : (269 / 125 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (2221 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (5981 / 20000 : ℝ) (561 / 3125 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC20 using 1; norm_num)

/-- (C) for piece 21. -/
theorem condC21 : CondC (29207 / 100000 : ℝ) (39096263 / 100000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 21. -/
theorem piece21 (h ℓ : ℕ) (hlo : (2221 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (286 / 125 : ℝ) * h) :
    LevelMultipliers h ℓ (29207 / 100000 : ℝ) (17603 / 100000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC21 using 1; norm_num)

/-- (C) for piece 22. -/
theorem condC22 : CondC (7139 / 25000 : ℝ) (1235377 / 3125000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 22. -/
theorem piece22 (h ℓ : ℕ) (hlo : (286 / 125 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1177 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (7139 / 25000 : ℝ) (8639 / 50000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC22 using 1; norm_num)

/-- (C) for piece 23. -/
theorem condC23 : CondC (1397 / 5000 : ℝ) (1997369 / 5000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 23. -/
theorem piece23 (h ℓ : ℕ) (hlo : (1177 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (121 / 50 : ℝ) * h) :
    LevelMultipliers h ℓ (1397 / 5000 : ℝ) (1697 / 10000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC23 using 1; norm_num)

/-- (C) for piece 24. -/
theorem condC24 : CondC (1367 / 5000 : ℝ) (201707 / 500000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 24. -/
theorem piece24 (h ℓ : ℕ) (hlo : (121 / 50 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (311 / 125 : ℝ) * h) :
    LevelMultipliers h ℓ (1367 / 5000 : ℝ) (1667 / 10000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC24 using 1; norm_num)

/-- (C) for piece 25. -/
theorem condC25 : CondC (6687 / 25000 : ℝ) (2546157 / 6250000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 25. -/
theorem piece25 (h ℓ : ℕ) (hlo : (311 / 125 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (2559 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (6687 / 25000 : ℝ) (8187 / 50000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC25 using 1; norm_num)

/-- (C) for piece 26. -/
theorem condC26 : CondC (523 / 2000 : ℝ) (1645437 / 4000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 26. -/
theorem piece26 (h ℓ : ℕ) (hlo : (2559 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (527 / 200 : ℝ) * h) :
    LevelMultipliers h ℓ (523 / 2000 : ℝ) (643 / 4000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC26 using 1; norm_num)

/-- (C) for piece 27. -/
theorem condC27 : CondC (12767 / 50000 : ℝ) (8309209 / 20000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 27. -/
theorem piece27 (h ℓ : ℕ) (hlo : (527 / 200 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1359 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (12767 / 50000 : ℝ) (15767 / 100000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC27 using 1; norm_num)

/-- (C) for piece 28. -/
theorem condC28 : CondC (3111 / 12500 : ℝ) (5247099 / 12500000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 28. -/
theorem piece28 (h ℓ : ℕ) (hlo : (1359 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (2811 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (3111 / 12500 : ℝ) (3861 / 25000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC28 using 1; norm_num)

/-- (C) for piece 29. -/
theorem condC29 : CondC (4839 / 20000 : ℝ) (42437667 / 100000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 29. -/
theorem piece29 (h ℓ : ℕ) (hlo : (2811 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1459 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (4839 / 20000 : ℝ) (15097 / 100000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC29 using 1; norm_num)

/-- (C) for piece 30. -/
theorem condC30 : CondC (5859 / 25000 : ℝ) (10736781 / 25000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 30. -/
theorem piece30 (h ℓ : ℕ) (hlo : (1459 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (609 / 200 : ℝ) * h) :
    LevelMultipliers h ℓ (5859 / 25000 : ℝ) (7359 / 50000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC30 using 1; norm_num)

/-- (C) for piece 31. -/
theorem condC31 : CondC (11291 / 50000 : ℝ) (8703219 / 20000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 31. -/
theorem piece31 (h ℓ : ℕ) (hlo : (609 / 200 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1601 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (11291 / 50000 : ℝ) (14291 / 100000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC31 using 1; norm_num)

/-- (C) for piece 32. -/
theorem condC32 : CondC (21593 / 100000 : ℝ) (5521849 / 12500000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 4 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 32. -/
theorem piece32 (h ℓ : ℕ) (hlo : (1601 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (681 / 200 : ℝ) * h) :
    LevelMultipliers h ℓ (21593 / 100000 : ℝ) (3449 / 25000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC32 using 1; norm_num)

/-- (C) for piece 33. -/
theorem condC33 : CondC (20411 / 100000 : ℝ) (1798521 / 4000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 5 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 5 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 33. -/
theorem piece33 (h ℓ : ℕ) (hlo : (681 / 200 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (921 / 250 : ℝ) * h) :
    LevelMultipliers h ℓ (20411 / 100000 : ℝ) (2641 / 20000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC33 using 1; norm_num)

/-- (C) for piece 34. -/
theorem condC34 : CondC (9539 / 50000 : ℝ) (5731383 / 12500000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 5 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 5 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 34. -/
theorem piece34 (h ℓ : ℕ) (hlo : (921 / 250 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (4003 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (9539 / 50000 : ℝ) (6223 / 50000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC34 using 1; norm_num)

/-- (C) for piece 35. -/
theorem condC35 : CondC (2223 / 12500 : ℝ) (4671501 / 10000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 6 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 6 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 35. -/
theorem piece35 (h ℓ : ℕ) (hlo : (4003 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (2171 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (2223 / 12500 : ℝ) (1167 / 10000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC35 using 1; norm_num)

/-- (C) for piece 36. -/
theorem condC36 : CondC (663 / 4000 : ℝ) (4752319 / 10000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 7 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 7 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 36. -/
theorem piece36 (h ℓ : ℕ) (hlo : (2171 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (943 / 200 : ℝ) * h) :
    LevelMultipliers h ℓ (663 / 4000 : ℝ) (2189 / 20000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC36 using 1; norm_num)

/-- (C) for piece 37. -/
theorem condC37 : CondC (771 / 5000 : ℝ) (2416909 / 5000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 8 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 8 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 37. -/
theorem piece37 (h ℓ : ℕ) (hlo : (943 / 200 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (5137 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (771 / 5000 : ℝ) (2563 / 25000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC37 using 1; norm_num)

/-- (C) for piece 38. -/
theorem condC38 : CondC (357 / 2500 : ℝ) (1535963 / 3125000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 7 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 7 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 38. -/
theorem piece38 (h ℓ : ℕ) (hlo : (5137 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (2817 / 500 : ℝ) * h) :
    LevelMultipliers h ℓ (357 / 2500 : ℝ) (299 / 3125 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC38 using 1; norm_num)

/-- (C) for piece 39. -/
theorem condC39 : CondC (13119 / 100000 : ℝ) (24989607 / 50000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 7 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 7 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 39. -/
theorem piece39 (h ℓ : ℕ) (hlo : (2817 / 500 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (25 / 4 : ℝ) * h) :
    LevelMultipliers h ℓ (13119 / 100000 : ℝ) (8871 / 100000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC39 using 1; norm_num)

/-- (C) for piece 40. -/
theorem condC40 : CondC (2379 / 20000 : ℝ) (8137 / 16000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 7 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 7 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 40. -/
theorem piece40 (h ℓ : ℕ) (hlo : (25 / 4 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (883 / 125 : ℝ) * h) :
    LevelMultipliers h ℓ (2379 / 20000 : ℝ) (8137 / 100000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC40 using 1; norm_num)

/-- (C) for piece 41. -/
theorem condC41 : CondC (10559 / 100000 : ℝ) (1295361 / 2500000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 8 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 8 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 41. -/
theorem piece41 (h ℓ : ℕ) (hlo : (883 / 125 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (1647 / 200 : ℝ) * h) :
    LevelMultipliers h ℓ (10559 / 100000 : ℝ) (1467 / 20000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC41 using 1; norm_num)

/-- (C) for piece 42. -/
theorem condC42 : CondC (9047 / 100000 : ℝ) (2646729 / 5000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 7 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 7 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 42. -/
theorem piece42 (h ℓ : ℕ) (hlo : (1647 / 200 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (10137 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (9047 / 100000 : ℝ) (1607 / 25000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC42 using 1; norm_num)

/-- (C) for piece 43. -/
theorem condC43 : CondC (7257 / 100000 : ℝ) (27136749 / 50000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 6 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 6 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 43. -/
theorem piece43 (h ℓ : ℕ) (hlo : (10137 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (13951 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (7257 / 100000 : ℝ) (2677 / 50000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC43 using 1; norm_num)

/-- (C) for piece 44. -/
theorem condC44 : CondC (5019 / 100000 : ℝ) (55957461 / 100000000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 5 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 5 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 44. -/
theorem piece44 (h ℓ : ℕ) (hlo : (13951 / 1000 : ℝ) * h ≤ ℓ)
    (hhi : (ℓ : ℝ) ≤ (26339 / 1000 : ℝ) * h) :
    LevelMultipliers h ℓ (5019 / 100000 : ℝ) (4011 / 100000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact condB _ _ _ h ℓ (by norm_num) (by norm_num) hhi
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC44 using 1; norm_num)

/-- (C) for piece 45. -/
theorem condC45 : CondC (1 / 40 : ℝ) (26339 / 40000 : ℝ) := by
  refine condC_of _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quad _ _ (0 : ℝ) (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (531 / 2000 : ℝ) (97 / 200 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (529 / 2000 : ℝ) (12 / 25 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (97 / 400 : ℝ) (17 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (13 / 100 : ℝ) (1 / 5 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)
  · exact quad _ _ (1 / 40 : ℝ) (1 / 40 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
      (by intro x d hd hdx hx; interval_cases x <;> interval_cases d <;> norm_num)

/-- The multipliers of piece 45. -/
theorem piece45 (h ℓ : ℕ) (hlo : (26339 / 1000 : ℝ) * h ≤ ℓ) :
    LevelMultipliers h ℓ (1 / 40 : ℝ) (1 / 40 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [sub_self, mul_zero]
    positivity
  · exact condA _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact condC _ _ _ (by norm_num) h ℓ hlo (by convert condC45 using 1; norm_num)

theorem HH_le_qq (x d : ℕ) (hd : 1 ≤ d) (hdx : d ≤ x) : HH x d ≤ qq x d := by
  have := condC_one x d hd hdx
  linarith

/-- The multipliers of a level with `h` high players and `ℓ` low players. -/
theorem pieces (h ℓ : ℕ) : ∃ lam c : ℝ, LevelMultipliers h ℓ lam c := by
  have h0 : (0 : ℝ) * h ≤ ℓ := by rw [zero_mul]; exact Nat.cast_nonneg ℓ
  rcases le_or_gt (ℓ : ℝ) ((181 / 500 : ℝ) * h) with a0 | b0
  · exact ⟨_, _, piece0 h ℓ h0 a0⟩
  rcases le_or_gt (ℓ : ℝ) ((491 / 1000 : ℝ) * h) with a1 | b1
  · exact ⟨_, _, piece1 h ℓ b0.le a1⟩
  rcases le_or_gt (ℓ : ℝ) ((281 / 500 : ℝ) * h) with a2 | b2
  · exact ⟨_, _, piece2 h ℓ b1.le a2⟩
  rcases le_or_gt (ℓ : ℝ) ((611 / 1000 : ℝ) * h) with a3 | b3
  · exact ⟨_, _, piece3 h ℓ b2.le a3⟩
  rcases le_or_gt (ℓ : ℝ) ((13 / 20 : ℝ) * h) with a4 | b4
  · exact ⟨_, _, piece4 h ℓ b3.le a4⟩
  rcases le_or_gt (ℓ : ℝ) ((137 / 200 : ℝ) * h) with a5 | b5
  · exact ⟨_, _, piece5 h ℓ b4.le a5⟩
  rcases le_or_gt (ℓ : ℝ) ((719 / 1000 : ℝ) * h) with a6 | b6
  · exact ⟨_, _, piece6 h ℓ b5.le a6⟩
  rcases le_or_gt (ℓ : ℝ) ((757 / 1000 : ℝ) * h) with a7 | b7
  · exact ⟨_, _, piece7 h ℓ b6.le a7⟩
  rcases le_or_gt (ℓ : ℝ) ((803 / 1000 : ℝ) * h) with a8 | b8
  · exact ⟨_, _, piece8 h ℓ b7.le a8⟩
  rcases le_or_gt (ℓ : ℝ) ((867 / 1000 : ℝ) * h) with a9 | b9
  · exact ⟨_, _, piece9 h ℓ b8.le a9⟩
  rcases le_or_gt (ℓ : ℝ) ((487 / 500 : ℝ) * h) with a10 | b10
  · exact ⟨_, _, piece10 h ℓ b9.le a10⟩
  rcases le_or_gt (ℓ : ℝ) ((1179 / 1000 : ℝ) * h) with a11 | b11
  · exact ⟨_, _, piece11 h ℓ b10.le a11⟩
  rcases le_or_gt (ℓ : ℝ) ((347 / 250 : ℝ) * h) with a12 | b12
  · exact ⟨_, _, piece12 h ℓ b11.le a12⟩
  rcases le_or_gt (ℓ : ℝ) ((781 / 500 : ℝ) * h) with a13 | b13
  · exact ⟨_, _, piece13 h ℓ b12.le a13⟩
  rcases le_or_gt (ℓ : ℝ) ((17 / 10 : ℝ) * h) with a14 | b14
  · exact ⟨_, _, piece14 h ℓ b13.le a14⟩
  rcases le_or_gt (ℓ : ℝ) ((363 / 200 : ℝ) * h) with a15 | b15
  · exact ⟨_, _, piece15 h ℓ b14.le a15⟩
  rcases le_or_gt (ℓ : ℝ) ((1913 / 1000 : ℝ) * h) with a16 | b16
  · exact ⟨_, _, piece16 h ℓ b15.le a16⟩
  rcases le_or_gt (ℓ : ℝ) ((2 : ℝ) * h) with a17 | b17
  · exact ⟨_, _, piece17 h ℓ b16.le a17⟩
  rcases le_or_gt (ℓ : ℝ) ((2079 / 1000 : ℝ) * h) with a18 | b18
  · exact ⟨_, _, piece18 h ℓ b17.le a18⟩
  rcases le_or_gt (ℓ : ℝ) ((269 / 125 : ℝ) * h) with a19 | b19
  · exact ⟨_, _, piece19 h ℓ b18.le a19⟩
  rcases le_or_gt (ℓ : ℝ) ((2221 / 1000 : ℝ) * h) with a20 | b20
  · exact ⟨_, _, piece20 h ℓ b19.le a20⟩
  rcases le_or_gt (ℓ : ℝ) ((286 / 125 : ℝ) * h) with a21 | b21
  · exact ⟨_, _, piece21 h ℓ b20.le a21⟩
  rcases le_or_gt (ℓ : ℝ) ((1177 / 500 : ℝ) * h) with a22 | b22
  · exact ⟨_, _, piece22 h ℓ b21.le a22⟩
  rcases le_or_gt (ℓ : ℝ) ((121 / 50 : ℝ) * h) with a23 | b23
  · exact ⟨_, _, piece23 h ℓ b22.le a23⟩
  rcases le_or_gt (ℓ : ℝ) ((311 / 125 : ℝ) * h) with a24 | b24
  · exact ⟨_, _, piece24 h ℓ b23.le a24⟩
  rcases le_or_gt (ℓ : ℝ) ((2559 / 1000 : ℝ) * h) with a25 | b25
  · exact ⟨_, _, piece25 h ℓ b24.le a25⟩
  rcases le_or_gt (ℓ : ℝ) ((527 / 200 : ℝ) * h) with a26 | b26
  · exact ⟨_, _, piece26 h ℓ b25.le a26⟩
  rcases le_or_gt (ℓ : ℝ) ((1359 / 500 : ℝ) * h) with a27 | b27
  · exact ⟨_, _, piece27 h ℓ b26.le a27⟩
  rcases le_or_gt (ℓ : ℝ) ((2811 / 1000 : ℝ) * h) with a28 | b28
  · exact ⟨_, _, piece28 h ℓ b27.le a28⟩
  rcases le_or_gt (ℓ : ℝ) ((1459 / 500 : ℝ) * h) with a29 | b29
  · exact ⟨_, _, piece29 h ℓ b28.le a29⟩
  rcases le_or_gt (ℓ : ℝ) ((609 / 200 : ℝ) * h) with a30 | b30
  · exact ⟨_, _, piece30 h ℓ b29.le a30⟩
  rcases le_or_gt (ℓ : ℝ) ((1601 / 500 : ℝ) * h) with a31 | b31
  · exact ⟨_, _, piece31 h ℓ b30.le a31⟩
  rcases le_or_gt (ℓ : ℝ) ((681 / 200 : ℝ) * h) with a32 | b32
  · exact ⟨_, _, piece32 h ℓ b31.le a32⟩
  rcases le_or_gt (ℓ : ℝ) ((921 / 250 : ℝ) * h) with a33 | b33
  · exact ⟨_, _, piece33 h ℓ b32.le a33⟩
  rcases le_or_gt (ℓ : ℝ) ((4003 / 1000 : ℝ) * h) with a34 | b34
  · exact ⟨_, _, piece34 h ℓ b33.le a34⟩
  rcases le_or_gt (ℓ : ℝ) ((2171 / 500 : ℝ) * h) with a35 | b35
  · exact ⟨_, _, piece35 h ℓ b34.le a35⟩
  rcases le_or_gt (ℓ : ℝ) ((943 / 200 : ℝ) * h) with a36 | b36
  · exact ⟨_, _, piece36 h ℓ b35.le a36⟩
  rcases le_or_gt (ℓ : ℝ) ((5137 / 1000 : ℝ) * h) with a37 | b37
  · exact ⟨_, _, piece37 h ℓ b36.le a37⟩
  rcases le_or_gt (ℓ : ℝ) ((2817 / 500 : ℝ) * h) with a38 | b38
  · exact ⟨_, _, piece38 h ℓ b37.le a38⟩
  rcases le_or_gt (ℓ : ℝ) ((25 / 4 : ℝ) * h) with a39 | b39
  · exact ⟨_, _, piece39 h ℓ b38.le a39⟩
  rcases le_or_gt (ℓ : ℝ) ((883 / 125 : ℝ) * h) with a40 | b40
  · exact ⟨_, _, piece40 h ℓ b39.le a40⟩
  rcases le_or_gt (ℓ : ℝ) ((1647 / 200 : ℝ) * h) with a41 | b41
  · exact ⟨_, _, piece41 h ℓ b40.le a41⟩
  rcases le_or_gt (ℓ : ℝ) ((10137 / 1000 : ℝ) * h) with a42 | b42
  · exact ⟨_, _, piece42 h ℓ b41.le a42⟩
  rcases le_or_gt (ℓ : ℝ) ((13951 / 1000 : ℝ) * h) with a43 | b43
  · exact ⟨_, _, piece43 h ℓ b42.le a43⟩
  rcases le_or_gt (ℓ : ℝ) ((26339 / 1000 : ℝ) * h) with a44 | b44
  · exact ⟨_, _, piece44 h ℓ b43.le a44⟩
  exact ⟨_, _, piece45 h ℓ b44.le⟩

end LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469
