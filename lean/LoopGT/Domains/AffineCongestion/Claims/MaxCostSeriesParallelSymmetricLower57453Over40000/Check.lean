module

public import LoopGT.Domains.AffineCongestion.Claims.MaxCostSeriesParallelSymmetricLower57453Over40000.Chain

/-!
# The chain's costs in integers

The kernel checks the ratio of `Chain.lean` on a large instance faster in natural numbers than in
rationals. Scaled by a positive rational `s`, the costs `cc k₀ L` and `oo k₀ y₀ L` are the natural
numbers of `runI k₀ y₀ L`, a recursion that multiplies both by `l + 2` at a level of load `l`
(`runI_spec`), so the inequality between them is one between natural numbers (`ratio_of_checkI`).
-/

@[expose] public section

namespace LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricLower57453Over40000

/-- One level of load `l`: from the number of players minus one, the scaled cost of every player
in the equilibrium and the scaled total cost of the profile, to those after the level. -/
def stepI (l : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.1 + 1 + l, s.2.1 * ((s.1 + 1) * (l + 2) + (l + 1) * (l + 1)),
    (s.1 + l + 2) * ((l + 2) * s.2.2 + s.2.1))

/-- The integer form of `np k₀ L`, `cc k₀ L` and `oo k₀ y₀ L`. -/
def runI (k₀ y₀ : ℕ) : List ℕ → ℕ × ℕ × ℕ
  | [] => (k₀, k₀ + 1, y₀ * y₀)
  | l :: L => stepI l (runI k₀ y₀ L)

/-- `p * (oo + w * cc) < q * (np + 1) * cc`, in the integer form. -/
def checkI (k₀ y₀ w p q : ℕ) (L : List ℕ) : Bool :=
  let s := runI k₀ y₀ L
  p * (s.2.2 + w * s.2.1) < q * ((s.1 + 1) * s.2.1)

theorem runI_spec (k₀ y₀ : ℕ) : ∀ L : List ℕ, ∃ s : ℚ, 0 < s ∧
    (runI k₀ y₀ L).1 = np k₀ L ∧ cc k₀ L = s * (runI k₀ y₀ L).2.1 ∧
      oo k₀ y₀ L = s * (runI k₀ y₀ L).2.2
  | [] => ⟨1, one_pos, rfl, by simp [cc, runI], by simp [oo, runI]⟩
  | l :: L => by
    obtain ⟨s, hs, hn, hc, ho⟩ := runI_spec k₀ y₀ L
    have hl : (0 : ℚ) < (l : ℚ) + 2 := by positivity
    refine ⟨s / ((l : ℚ) + 2), div_pos hs hl, ?_, ?_, ?_⟩
    · simp only [runI, stepI, np, hn]
    · simp only [cc, runI, stepI, hc, ← hn]
      push_cast
      field_simp
    · simp only [oo, runI, stepI, hc, ho, ← hn]
      push_cast
      field_simp
      ring

theorem oo_nonneg (k₀ y₀ : ℕ) (L : List ℕ) : 0 ≤ oo k₀ y₀ L := by
  obtain ⟨s, hs, -, -, ho⟩ := runI_spec k₀ y₀ L
  rw [ho]
  positivity

theorem ratio_of_checkI {k₀ y₀ w p q : ℕ} {L : List ℕ} (hq : 0 < q)
    (h : checkI k₀ y₀ w p q L = true) :
    ((p : ℚ) / q) * (oo k₀ y₀ L + w * cc k₀ L) < ((np k₀ L : ℚ) + 1) * cc k₀ L := by
  obtain ⟨s, hs, hn, hc, ho⟩ := runI_spec k₀ y₀ L
  simp only [checkI, decide_eq_true_eq] at h
  have h' : ((p : ℚ) * ((runI k₀ y₀ L).2.2 + w * (runI k₀ y₀ L).2.1)) <
      (q : ℚ) * (((runI k₀ y₀ L).1 + 1) * (runI k₀ y₀ L).2.1) := by
    exact_mod_cast h
  rw [hc, ho, ← hn]
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div, div_lt_iff₀ hq']
  have := mul_lt_mul_of_pos_left h' hs
  nlinarith [this]

end LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricLower57453Over40000
