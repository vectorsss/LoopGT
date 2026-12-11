module

public import LoopGT.Domains.BudgetAggregation.Challenges.EveryNormProportional.Calibration.Basic

/-!
# Calibration of `every_norm_proportional`: the `ℓ_1` norm

[BGSS25], Theorem 1, with three voters and three projects: no mechanism is strategy-proof, Pareto
efficient and proportional for the `ℓ_1` norm. The proof is the one of the source. Its profiles
`P(1)` to `P(4)` fix the outcome at `((1/2, 1/2, 0), e_1, e_2)`, which is `(1/6, 1/2, 1/3)`
(`outcome_half`). The same argument with the projects `0` and `2` exchanged fixes the outcome at
`(e_0, e_1, (0, 1/2, 1/2))`, its profile `P(6)`. At its profile `P(5)`,
`((1/2, 1/2, 0), e_1, (0, 1/2, 1/2))`, voter `0` then needs a share of at most `1/6` for project
`2`, and voter `2` one of at least `1/3`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.EveryNormProportional.Calibration

open LoopGT.BudgetAggregation Environment

/-! ## Moving budget from one project to another -/

/-- The division `q` after the amount `ε` is moved from the project `a` to the project `b`. -/
def shift {m : ℕ} (q : Division m) (a b : Fin m) (ε : ℝ) (h0 : 0 ≤ ε) (ha : ε ≤ q.share a) :
    Division m where
  share j := q.share j - (if j = a then ε else 0) + (if j = b then ε else 0)
  share_nonneg j := by
    have hj := q.share_nonneg j
    by_cases h1 : j = a
    · subst h1
      split_ifs <;> linarith
    · rw [ite_eq_right h1]
      split_ifs <;> linarith
  sum_share := by
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, q.sum_share]

theorem taxicab_shift_le {n m : ℕ} (p q : Division m) {a b : Fin m} (hab : a ≠ b) {ε α β : ℝ}
    (h0 : 0 ≤ ε) (ha : ε ≤ q.share a)
    (hα : |p.share a - (q.share a - ε)| ≤ |p.share a - q.share a| + α)
    (hβ : |p.share b - (q.share b + ε)| ≤ |p.share b - q.share b| + β) :
    (taxicab n m).disutility p (shift q a b ε h0 ha) ≤ (taxicab n m).disutility p q + α + β := by
  rw [taxicab_disutility, taxicab_disutility]
  calc ∑ j, |p.share j - (shift q a b ε h0 ha).share j|
      ≤ ∑ j, (|p.share j - q.share j| + (if j = a then α else 0) + (if j = b then β else 0)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [shift]
        by_cases h1 : j = a
        · subst h1
          simpa [hab] using hα
        · by_cases h2 : j = b
          · subst h2
            simpa [h1] using hβ
          · simp [h1, h2]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- If each voter gives nothing to `a` or at least `t` to `b`, and one voter does both, then an
efficient division that gives something to `a` gives at least `t` to `b`. -/
theorem le_share_of_efficient {n m : ℕ} {P : Fin n → Division m} {q : Division m}
    (hq : (taxicab n m).IsParetoEfficientAt P q) {a b : Fin m} (hab : a ≠ b) {t : ℝ}
    (h : ∀ i, (P i).share a = 0 ∨ t ≤ (P i).share b) {k : Fin n} (hk : (P k).share a = 0)
    (hk' : t ≤ (P k).share b) (ha : 0 < q.share a) : t ≤ q.share b := by
  by_contra hcon
  push Not at hcon
  let ε : ℝ := min (q.share a) (t - q.share b)
  have hε : 0 < ε := lt_min ha (sub_pos.mpr hcon)
  have hεa : ε ≤ q.share a := min_le_left _ _
  have hεb : ε ≤ t - q.share b := min_le_right _ _
  have goodA : ∀ p : Division m, p.share a = 0 →
      |p.share a - (q.share a - ε)| ≤ |p.share a - q.share a| + -ε := by
    intro p hp
    rw [hp, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  have goodB : ∀ p : Division m, t ≤ p.share b →
      |p.share b - (q.share b + ε)| ≤ |p.share b - q.share b| + -ε := by
    intro p hp
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have badA : ∀ p : Division m, |p.share a - (q.share a - ε)| ≤ |p.share a - q.share a| + ε := by
    intro p
    have h1 := abs_add_le (p.share a - q.share a) ε
    rw [abs_of_pos hε] at h1
    rwa [show p.share a - (q.share a - ε) = p.share a - q.share a + ε by ring]
  have badB : ∀ p : Division m, |p.share b - (q.share b + ε)| ≤ |p.share b - q.share b| + ε := by
    intro p
    have h1 := abs_sub (p.share b - q.share b) ε
    rw [abs_of_pos hε] at h1
    rwa [show p.share b - (q.share b + ε) = p.share b - q.share b - ε by ring]
  refine hq ⟨shift q a b ε hε.le hεa, fun i => ?_, k, ?_⟩
  · rcases h i with hi | hi
    · have := taxicab_shift_le (n := n) (P i) q hab hε.le hεa (goodA _ hi) (badB _)
      linarith
    · have := taxicab_shift_le (n := n) (P i) q hab hε.le hεa (badA _) (goodB _ hi)
      linarith
  · have := taxicab_shift_le (n := n) (P k) q hab hε.le hεa (goodA _ hk) (goodB _ hk')
    linarith

/-! ## The profiles -/

/-- The division that gives `t` to the project `1` and the rest to the project `a`. -/
def edge (a : Fin 3) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Division 3 :=
  (unitDivision a).mix (unitDivision 1) t h0 h1

/-- The inequalities of [BGSS25] for the outcomes `(x, y, z)` at its profile `P(1)` and `(u, v, w)`
at `P(3)`. -/
theorem eq_of_inequalities {x y z u v w : ℝ} (hz : 0 ≤ z) (hs : x + y + z = 1)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hs' : u + v + w = 1)
    (h1 : |1 / 2 - x| + |1 / 2 - y| + |0 - z| ≤ 2 / 3)
    (e1 : 0 < x → 1 / 2 ≤ y)
    (h3 : |1 / 4 - u| + |3 / 4 - v| + |0 - w| ≤ 2 / 3)
    (h4 : 2 / 3 ≤ |0 - u| + |1 - v| + |0 - w|) (e3 : 0 < u → 3 / 4 ≤ v)
    (h5 : |1 / 4 - u| + |3 / 4 - v| + |0 - w| ≤ |1 / 4 - x| + |3 / 4 - y| + |0 - z|) :
    x = 1 / 6 ∧ y = 1 / 2 ∧ z = 1 / 3 := by
  rw [abs_of_nonpos (by linarith : 0 - u ≤ 0), abs_of_nonneg (by linarith : 0 ≤ 1 - v),
    abs_of_nonpos (by linarith : 0 - w ≤ 0)] at h4
  rw [abs_of_nonpos (by linarith : 0 - z ≤ 0)] at h1 h5
  rw [abs_of_nonpos (by linarith : 0 - w ≤ 0)] at h3 h5
  have hx6 : 1 / 6 ≤ x := by
    linarith [le_abs_self (1 / 2 - x), neg_abs_le (1 / 2 - y), le_abs_self (1 / 2 - y)]
  have hy2 : 1 / 2 ≤ y := e1 (by linarith)
  have hu0 : u = 0 := by
    by_contra hne
    have := e3 (lt_of_le_of_ne hu (Ne.symm hne))
    linarith
  subst hu0
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4 - 0),
    abs_of_nonneg (by linarith : 0 ≤ 3 / 4 - v)] at h3 h5
  have hw3 : w = 1 / 3 := by linarith
  have hz3 : 1 / 3 ≤ z := by
    rcases abs_cases (1 / 4 - x) with ⟨k, _⟩ | ⟨k, _⟩ <;>
      rcases abs_cases (3 / 4 - y) with ⟨l, _⟩ | ⟨l, _⟩ <;>
      rw [k, l] at h5 <;>
      linarith
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The outcome at the profile `P(1)` of [BGSS25]. Here `g` maps a report of one voter to the
outcome, while another voter reports `e_1` and the third `e_c`, and `a` is the third project. -/
theorem outcome_half {g : Division 3 → Division 3} {a c : Fin 3}
    (hac : a = 0 ∧ c = 2 ∨ a = 2 ∧ c = 0)
    (hA : ∀ p r, (taxicab 3 3).disutility p (g p) ≤ (taxicab 3 3).disutility p (g r))
    (hP : ∀ t h0 h1, 0 < (g (edge a t h0 h1)).share a → t ≤ (g (edge a t h0 h1)).share 1)
    (h2 : ∀ j, (g (unitDivision a)).share j = 1 / 3)
    (h4 : (g (unitDivision 1)).share a = 0 ∧ (g (unitDivision 1)).share 1 = 2 / 3 ∧
      (g (unitDivision 1)).share c = 1 / 3) :
    (g (edge a (1 / 2) (by norm_num) (by norm_num))).share a = 1 / 6 ∧
      (g (edge a (1 / 2) (by norm_num) (by norm_num))).share 1 = 1 / 2 ∧
      (g (edge a (1 / 2) (by norm_num) (by norm_num))).share c = 1 / 3 := by
  have dist : ∀ p q : Division 3, (taxicab 3 3).disutility p q =
      |p.share a - q.share a| + |p.share 1 - q.share 1| + |p.share c - q.share c| := by
    intro p q
    rw [taxicab_disutility_three]
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · ring
  have sum : ∀ p : Division 3, p.share a + p.share 1 + p.share c = 1 := by
    intro p
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [sum_three p]
  have hca : c ≠ a := by rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hc1 : c ≠ 1 := by rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have ha1 : a ≠ 1 := by rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have edge_a : ∀ t h0 h1, (edge a t h0 h1).share a = 1 - t := fun t h0 h1 => by
    simp [edge, Division.mix, unitDivision, ha1]
  have edge_1 : ∀ t h0 h1, (edge a t h0 h1).share 1 = t := fun t h0 h1 => by
    simp [edge, Division.mix, unitDivision, ha1.symm]
  have edge_c : ∀ t h0 h1, (edge a t h0 h1).share c = 0 := fun t h0 h1 => by
    simp [edge, Division.mix, unitDivision, hca, hc1]
  have hh : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hq : (0 : ℝ) ≤ 3 / 4 ∧ (3 / 4 : ℝ) ≤ 1 := by norm_num
  have e1 := hP _ hh.1 hh.2
  have e3 := hP _ hq.1 hq.2
  have p1a : (edge a (1 / 2) hh.1 hh.2).share a = 1 / 2 := by rw [edge_a]; norm_num
  have p1b := edge_1 _ hh.1 hh.2
  have p1c := edge_c _ hh.1 hh.2
  have p3a : (edge a (3 / 4) hq.1 hq.2).share a = 1 / 4 := by rw [edge_a]; norm_num
  have p3b := edge_1 _ hq.1 hq.2
  have p3c := edge_c _ hq.1 hq.2
  generalize edge a (1 / 2) hh.1 hh.2 = p1 at *
  generalize edge a (3 / 4) hq.1 hq.2 = p3 at *
  have u1a : (unitDivision (1 : Fin 3)).share a = 0 := by simp [unitDivision, ha1]
  have u1 : (unitDivision (1 : Fin 3)).share 1 = 1 := by simp [unitDivision]
  have u1c : (unitDivision (1 : Fin 3)).share c = 0 := by simp [unitDivision, hc1]
  have i1 := hA p1 (unitDivision a)
  have i3 := hA p3 (unitDivision 1)
  have i4 := hA (unitDivision 1) p3
  have i5 := hA p3 p1
  rw [dist, dist, p1a, p1b, p1c, h2, h2, h2] at i1
  rw [dist, dist, p3a, p3b, p3c, h4.1, h4.2.1, h4.2.2] at i3
  rw [dist, dist, u1a, u1, u1c, h4.1, h4.2.1, h4.2.2] at i4
  rw [dist, dist, p3a, p3b, p3c] at i5
  refine eq_of_inequalities ((g p1).share_nonneg c) (sum _) ((g p3).share_nonneg a)
    ((g p3).share_nonneg c) (sum _) (i1.trans ?_) e1 (i3.trans ?_) (le_trans ?_ i4) e3 i5 <;>
    norm_num [abs_of_nonneg, abs_of_nonpos]

/-- Two profiles that differ in the report of one voter. -/
theorem update_zero (p q r p' : Division 3) :
    Function.update (![p, q, r] : Fin 3 → Division 3) 0 p' = ![p', q, r] := by
  ext i : 1
  fin_cases i <;> rfl

theorem update_two (p q r r' : Division 3) :
    Function.update (![p, q, r] : Fin 3 → Division 3) 2 r' = ![p, q, r'] := by
  ext i : 1
  fin_cases i <;> rfl

/-- A proportional mechanism at a profile of three unit divisions. -/
theorem taxicab_three_proportional {A : (taxicab 3 3).Mechanism}
    (hA : (taxicab 3 3).Proportional A) (a b c j : Fin 3) :
    (A ![unitDivision a, unitDivision b, unitDivision c]).share j =
      1 / 3 * ((unitDivision a).share j + (unitDivision b).share j + (unitDivision c).share j) := by
  have h := hA ![unitDivision a, unitDivision b, unitDivision c]
    (fun i => by
      change Fin 3 at i
      fin_cases i
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
      · exact ⟨c, rfl⟩) j
  rw [h, Fin.sum_univ_three]
  rfl

/-- [BGSS25], Theorem 1, with three voters and three projects. -/
theorem taxicab_three (A : (taxicab 3 3).Mechanism) : ¬ IsCounterexample (taxicab 3 3) A := by
  rintro ⟨hSP, hPE, hPr⟩
  have sp0 : ∀ p q r p', (taxicab 3 3).disutility p (A ![p, q, r]) ≤
      (taxicab 3 3).disutility p (A ![p', q, r]) := by
    intro p q r p'
    have h := hSP ![p, q, r] (0 : Fin 3) p'
    rwa [update_zero] at h
  have sp2 : ∀ p q r r', (taxicab 3 3).disutility r (A ![p, q, r]) ≤
      (taxicab 3 3).disutility r (A ![p, q, r']) := by
    intro p q r r'
    have h := hSP ![p, q, r] (2 : Fin 3) r'
    rwa [update_two] at h
  have hh : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
  -- the outcome at the profile `P(1)`
  obtain ⟨x0, x1, x2⟩ := outcome_half (a := 0) (c := 2)
    (g := fun p => A ![p, unitDivision 1, unitDivision 2]) (Or.inl ⟨rfl, rfl⟩)
    (fun p r => sp0 p _ _ r)
    (fun t h0 h1 h => le_share_of_efficient (hPE ![edge 0 t h0 h1, unitDivision 1, unitDivision 2])
      (a := (0 : Fin 3)) (b := (1 : Fin 3)) (k := (1 : Fin 3)) (by decide)
      (fun i => by
        fin_cases i
        · exact Or.inr (by simp [edge, Division.mix, unitDivision])
        · exact Or.inl (by simp [unitDivision])
        · exact Or.inl (by simp [unitDivision]))
      (by simp [unitDivision]) (by simpa [unitDivision] using h1) h)
    (fun j => by
      rw [taxicab_three_proportional hPr]
      fin_cases j <;> norm_num [unitDivision])
    (by
      simp only [taxicab_three_proportional hPr]
      norm_num [unitDivision])
  -- the outcome at the profile `P(6)`
  obtain ⟨y2, y1, y0⟩ := outcome_half (a := 2) (c := 0)
    (g := fun p => A ![unitDivision 0, unitDivision 1, p]) (Or.inr ⟨rfl, rfl⟩)
    (fun p r => sp2 _ _ p r)
    (fun t h0 h1 h => le_share_of_efficient (hPE ![unitDivision 0, unitDivision 1, edge 2 t h0 h1])
      (a := (2 : Fin 3)) (b := (1 : Fin 3)) (k := (1 : Fin 3)) (by decide)
      (fun i => by
        fin_cases i
        · exact Or.inl (by simp [unitDivision])
        · exact Or.inl (by simp [unitDivision])
        · exact Or.inr (by simp [edge, Division.mix, unitDivision]))
      (by simp [unitDivision]) (by simpa [unitDivision] using h1) h)
    (fun j => by
      rw [taxicab_three_proportional hPr]
      fin_cases j <;> norm_num [unitDivision])
    (by
      simp only [taxicab_three_proportional hPr]
      norm_num [unitDivision])
  -- the profile `P(5)`
  have i0 := sp0 (edge 0 (1 / 2) hh.1 hh.2) (unitDivision 1) (edge 2 (1 / 2) hh.1 hh.2)
    (unitDivision 0)
  have i2 := sp2 (edge 0 (1 / 2) hh.1 hh.2) (unitDivision 1) (edge 2 (1 / 2) hh.1 hh.2)
    (unitDivision 2)
  rw [taxicab_disutility_three, taxicab_disutility_three] at i0 i2
  simp only at x0 x1 x2 y0 y1 y2
  rw [y0, y1, y2] at i0
  rw [x0, x1, x2] at i2
  generalize A ![edge 0 (1 / 2) hh.1 hh.2, unitDivision 1, edge 2 (1 / 2) hh.1 hh.2] = q at i0 i2
  have hq := sum_three q
  norm_num [edge, Division.mix, unitDivision, abs_of_nonneg, abs_of_nonpos] at i0 i2
  have k0 := le_abs_self (1 / 2 - q.share 0)
  have k1 := le_abs_self (1 / 2 - q.share 1)
  have k2 := le_abs_self (q.share 2)
  have l0 := le_abs_self (q.share 0)
  have l1 := neg_abs_le (1 / 2 - q.share 1)
  have l2 := le_abs_self (1 / 2 - q.share 2)
  linarith

end LoopGT.BudgetAggregation.Challenges.EveryNormProportional.Calibration
