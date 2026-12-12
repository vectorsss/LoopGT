module

public import Mathlib

/-!
# Solution `proportional_unanimous_four_projects_proof`: the median with uniform phantoms

For `n` values `x_0, ..., x_{n-1}` in `[-1, 1]`, the median `pmed x` of these values and the `n + 1`
phantoms `-1 + 2 k / n`, `k = 0, ..., n`. It is written as the maximum over the coalitions `S` of
`min(-1 + 2 |S| / n, min_{i ∈ S} x_i)`, so that it needs no sorting.

Everything follows from two counts, `Good x M`: at most `n (M + 1) / 2` of the values are above `M`,
and at most `n (1 - M) / 2` are below. Two numbers with both counts are equal (`Good.unique`), since
otherwise every value would be above the smaller or below the larger one. Hence the median does not
depend on the order of the values, it is `t` when every value is `t ∈ [-1, 1]`, and it is the mean
when every value is `1` or `-1`. And no value can move it closer to itself by changing
(`abs_sub_pmed_le`).
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.ProportionalUnanimousFourProjectsProof

open Finset

/-- The phantom `-1 + 2 k / n`. -/
def phantom (n k : ℕ) : ℝ :=
  -1 + 2 * k / n

/-- The value of the coalition `S`: the smallest of the phantom `-1 + 2 |S| / n` and the values of
its members. -/
def coalitionValue {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  S.fold min (phantom n S.card) x

/-- The median of the values and the phantoms. -/
def pmed {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (univ : Finset (Finset (Fin n))).sup' univ_nonempty (coalitionValue x)

/-- The two counts that determine the median. -/
def Good {n : ℕ} (x : Fin n → ℝ) (M : ℝ) : Prop :=
  ((univ.filter fun i => M < x i).card : ℝ) ≤ n * (M + 1) / 2 ∧
    ((univ.filter fun i => x i < M).card : ℝ) ≤ n * (1 - M) / 2

variable {n : ℕ}

theorem le_of_phantom_le (hn : 0 < n) {k : ℕ} {M : ℝ} (h : phantom n k ≤ M) :
    (k : ℝ) ≤ n * (M + 1) / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold phantom at h
  have : 2 * (k : ℝ) / n ≤ M + 1 := by linarith
  rw [div_le_iff₀ hn'] at this
  linarith

theorem le_of_le_phantom (hn : 0 < n) {k : ℕ} {M : ℝ} (h : M ≤ phantom n k) :
    (n : ℝ) * (M + 1) / 2 ≤ k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold phantom at h
  have : M + 1 ≤ 2 * (k : ℝ) / n := by linarith
  rw [le_div_iff₀ hn'] at this
  linarith

/-- The median has the two counts. -/
theorem good_pmed (hn : 0 < n) (x : Fin n → ℝ) : Good x (pmed x) := by
  set M := pmed x with hM
  constructor
  · set S := univ.filter fun i => M < x i
    have h : coalitionValue x S ≤ M := le_sup' (coalitionValue x) (mem_univ S)
    rcases (fold_min_le _).mp h with h | ⟨i, hi, h⟩
    · exact le_of_phantom_le hn h
    · exact absurd h (not_le.mpr (mem_filter.mp hi).2)
  · obtain ⟨S, -, hS⟩ := exists_mem_eq_sup' (univ_nonempty (α := Finset (Fin n))) (coalitionValue x)
    have hS : M = coalitionValue x S := hS
    have h := (le_fold_min _).mp (le_of_eq hS)
    have hk := le_of_le_phantom hn h.1
    have hdisj : Disjoint (univ.filter fun i => x i < M) S := by
      rw [disjoint_left]
      intro i hi hiS
      exact absurd (h.2 i hiS) (not_le.mpr (mem_filter.mp hi).2)
    have hcard := card_union_of_disjoint hdisj
    have hle : ((univ.filter fun i => x i < M) ∪ S).card ≤ n := by
      simpa using card_le_univ ((univ.filter fun i => x i < M) ∪ S)
    have : ((univ.filter fun i => x i < M).card : ℝ) + S.card ≤ n := by
      exact_mod_cast hcard ▸ hle
    linarith

/-- If every voter is in the first or the second set, the counts of the two cannot both be small
when `a < b`. -/
theorem cover_false (hn : 0 < n) {P Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q]
    {a b : ℝ} (hP : ((univ.filter P).card : ℝ) ≤ n * (a + 1) / 2)
    (hQ : ((univ.filter Q).card : ℝ) ≤ n * (1 - b) / 2) (hab : a < b)
    (hcov : ∀ i, P i ∨ Q i) : False := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (univ : Finset (Fin n)) ⊆ univ.filter P ∪ univ.filter Q := by
    intro i _
    rcases hcov i with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ i, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ i, h⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rw [card_univ, Fintype.card_fin] at h2
  have h3 : (n : ℝ) ≤ (univ.filter P).card + (univ.filter Q).card := by exact_mod_cast h2
  nlinarith

/-- Two numbers with the two counts are equal. -/
theorem Good.unique (hn : 0 < n) {x : Fin n → ℝ} {M M' : ℝ} (h : Good x M) (h' : Good x M') :
    M = M' := by
  have key : ∀ {a b : ℝ}, Good x a → Good x b → ¬ a < b := by
    intro a b ha hb hab
    exact cover_false hn ha.1 hb.2 hab fun i => by
      rcases lt_or_ge a (x i) with h | h
      · exact Or.inl h
      · exact Or.inr (h.trans_lt hab)
  rcases lt_trichotomy M M' with hlt | heq | hgt
  · exact absurd hlt (key h h')
  · exact heq
  · exact absurd hgt (key h' h)

theorem pmed_eq (hn : 0 < n) {x : Fin n → ℝ} {M : ℝ} (h : Good x M) : pmed x = M :=
  (good_pmed hn x).unique hn h

theorem card_filter_perm (σ : Equiv.Perm (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    (univ.filter fun i => p (σ i)).card = (univ.filter p).card := by
  rw [card_filter, card_filter]
  exact Equiv.sum_comp σ (fun i => if p i then 1 else 0)

/-- The median does not depend on the order of the values. -/
theorem pmed_perm (hn : 0 < n) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    pmed (fun i => x (σ i)) = pmed x := by
  refine pmed_eq hn ?_
  have h := good_pmed hn x
  refine ⟨?_, ?_⟩
  · rw [card_filter_perm σ (fun i => pmed x < x i)]
    exact h.1
  · rw [card_filter_perm σ (fun i => x i < pmed x)]
    exact h.2

/-- If every value is `t ∈ [-1, 1]`, the median is `t`. -/
theorem pmed_const (hn : 0 < n) {t : ℝ} (h0 : -1 ≤ t) (h1 : t ≤ 1) :
    pmed (fun _ : Fin n => t) = t := by
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he : (univ.filter fun _ : Fin n => t < t) = ∅ := by simp
  refine pmed_eq hn ⟨?_, ?_⟩ <;> rw [he, card_empty, Nat.cast_zero] <;> nlinarith

/-- If every value is `1` or `-1`, the median is their mean. -/
theorem pmed_signs (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, x i = 1 ∨ x i = -1) :
    pmed x = (∑ i, x i) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set A := univ.filter fun i => x i = 1
  have hsum : ∑ i, x i = 2 * (A.card : ℝ) - n := by
    have e : ∀ i, x i = 2 * (if x i = 1 then (1 : ℝ) else 0) - 1 := by
      intro i
      rcases hx i with h | h <;> simp [h] <;> norm_num
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole]
    simp [A]
  have hA : (A.card : ℝ) ≤ n := by
    have := card_le_univ A
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hcompl : ((univ.filter fun i => ¬ x i = 1).card : ℝ) = n - A.card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = 1)
    rw [card_univ, Fintype.card_fin] at this
    have : ((A.card + (univ.filter fun i => ¬ x i = 1).card : ℕ) : ℝ) = n := by
      exact_mod_cast this
    push_cast at this
    linarith
  set M := (∑ i, x i) / n
  have hM : (n : ℝ) * M = 2 * A.card - n := by
    rw [← hsum]
    show (n : ℝ) * ((∑ i, x i) / n) = _
    field_simp
  have hM1 : -1 ≤ M := by
    by_contra h
    rw [not_le] at h
    have : (n : ℝ) * M < n * (-1) := mul_lt_mul_of_pos_left h hn'
    have : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    linarith
  have hM2 : M ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have : (n : ℝ) * 1 < n * M := mul_lt_mul_of_pos_left h hn'
    linarith
  refine pmed_eq hn ⟨?_, ?_⟩
  · have hsub : (univ.filter fun i => M < x i) ⊆ A := by
      intro i hi
      have hi := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ i, ?_⟩
      rcases hx i with h | h
      · exact h
      · rw [h] at hi
        linarith
    have : ((univ.filter fun i => M < x i).card : ℝ) ≤ A.card := by
      exact_mod_cast card_le_card hsub
    linarith
  · have hsub : (univ.filter fun i => x i < M) ⊆ univ.filter fun i => ¬ x i = 1 := by
      intro i hi
      have hi := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ i, fun h => ?_⟩
      rw [h] at hi
      linarith
    have : ((univ.filter fun i => x i < M).card : ℝ) ≤ n - A.card := by
      rw [← hcompl]
      exact_mod_cast card_le_card hsub
    linarith

/-- A value that changes from `x_i` to `x'_i`, all others the same, moves the median no closer to
`x_i`. -/
theorem abs_sub_pmed_le (hn : 0 < n) {x x' : Fin n → ℝ} (i : Fin n)
    (h : ∀ j, j ≠ i → x' j = x j) : |x i - pmed x| ≤ |x i - pmed x'| := by
  have g := good_pmed hn x
  have g' := good_pmed hn x'
  set M := pmed x
  set M' := pmed x'
  rcases lt_trichotomy (x i) M with hlt | heq | hgt
  · have hMM : M ≤ M' := by
      by_contra hc
      rw [not_le] at hc
      exact cover_false hn g'.1 g.2 hc fun j => by
        by_cases hj : j = i
        · subst hj
          exact Or.inr hlt
        · rw [h j hj]
          rcases lt_or_ge M' (x j) with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (h1.trans_lt hc)
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  · rw [heq, sub_self, abs_zero]
    exact abs_nonneg _
  · have hMM : M' ≤ M := by
      by_contra hc
      rw [not_le] at hc
      exact cover_false hn g.1 g'.2 hc fun j => by
        by_cases hj : j = i
        · subst hj
          exact Or.inl hgt
        · rw [h j hj]
          rcases lt_or_ge M (x j) with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (h1.trans_lt hc)
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith

end LoopGT.BudgetAggregation.ProportionalUnanimousFourProjectsProof
