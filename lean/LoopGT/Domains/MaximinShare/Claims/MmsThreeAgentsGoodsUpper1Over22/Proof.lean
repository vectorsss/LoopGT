module

public import LoopGT.Domains.MaximinShare.Claims.MmsThreeAgentsGoodsUpper1Over22
public import LoopGT.Domains.MaximinShare.Claims.MmsThreeAgentsGoodsUpper1Over22.Pair

/-!
# Solution `mms_three_agents_goods_upper_1_over_22`: proof

Every instance with three agents and goods has a `21/22`-MMS allocation. Scale the values so that
every bundle of the maximin partition `P k` of the agent `k` is worth `22` to `k`, and suppose that
no allocation gives every agent `21`.

1. `exists_first`: if the agents other than `k` accepted different bundles of `P k`, then `k` could
   take the third. So they accept the same bundle of `P k`, and no other. Number it `0`.
2. `corner_lt`: take the partitions of two agents, which cut the items into nine cells, and all
   three agents. A case tree that the kernel checks (`not_obstruction` in `Pair.lean`) shows that
   the cell in the two bundles `0` is worth little to the three agents together.
3. `exists_alloc`: to each agent, one of the three bundles `0` is worth `22` and the other two
   more than `24`, while all items are worth `66`. So the bundles `0` overlap much, and the bounds
   of step 2 for the three pairs of agents contradict each other.
-/

@[expose] public section

namespace LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over22

/-! ## Items with scaled values -/

section Scaled

variable {ι : Type} [Fintype ι]

theorem sum_ite_and_right (p q : ι → Fin 3) (f : ι → ℝ) (i : Fin 3) :
    ∑ j : Fin 3, ∑ t, (if p t = i ∧ q t = j then f t else 0) =
      ∑ t, if p t = i then f t else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : p t = i <;> simp [h]

theorem sum_ite_and_left (p q : ι → Fin 3) (f : ι → ℝ) (j : Fin 3) :
    ∑ i : Fin 3, ∑ t, (if p t = i ∧ q t = j then f t else 0) =
      ∑ t, if q t = j then f t else 0 := by
  rw [← sum_ite_and_right q p f j]
  simp only [and_comm]

theorem sum_sum_ite (p : ι → Fin 3) (f : ι → ℝ) :
    ∑ i : Fin 3, ∑ t, (if p t = i then f t else 0) = ∑ t, f t := by
  rw [Finset.sum_comm]
  simp

/-- The value of an allocation that gives out whole cells. -/
theorem sum_cells (p q : ι → Fin 3) (f : ι → ℝ) (A : Fin 3 → Fin 3 → Fin 3) (k : Fin 3) :
    ∑ i, ∑ j, (if A i j = k then ∑ t, (if p t = i ∧ q t = j then f t else 0) else 0) =
      ∑ t, if A (p t) (q t) = k then f t else 0 := by
  have h (i j : Fin 3) : (if A i j = k then ∑ t, (if p t = i ∧ q t = j then f t else 0) else 0) =
      ∑ t, if p t = i ∧ q t = j then (if A (p t) (q t) = k then f t else 0) else 0 := by
    split_ifs with hA
    · refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : p t = i ∧ q t = j
      · simp [ht, hA]
      · simp [ht]
    · refine (Finset.sum_eq_zero fun t _ => ?_).symm
      by_cases ht : p t = i ∧ q t = j
      · simp [ht, hA]
      · simp [ht]
  simp only [h, sum_ite_and_right]
  exact sum_sum_ite p _

/-- Items whose value `w k t` to the agent `k` is nonnegative, and partitions `P k` in three bundles
worth `22` to their owner `k`, such that no allocation gives every agent `21`. -/
structure Stuck (w : Fin 3 → ι → ℝ) (P : Fin 3 → ι → Fin 3) : Prop where
  /-- The values are nonnegative. -/
  nonneg : ∀ k t, 0 ≤ w k t
  /-- The bundles of the agent `k` are worth `22` to her. -/
  part : ∀ k i, ∑ t, (if P k t = i then w k t else 0) = 22
  /-- No allocation gives every agent `21`. -/
  noAlloc : ∀ A : ι → Fin 3, ∃ k, ∑ t, (if A t = k then w k t else 0) < 21

variable {w : Fin 3 → ι → ℝ} {P : Fin 3 → ι → Fin 3}

theorem Stuck.total (h : Stuck w P) (k : Fin 3) : ∑ t, w k t = 66 := by
  rw [← sum_sum_ite (P k) (w k)]
  simp only [h.part, Fin.sum_univ_three]
  norm_num

/-- If `e` accepts a bundle of the agent `k`, then the third agent accepts no other. -/
theorem Stuck.lt_of_le (h : Stuck w P) {k e f : Fin 3} (hke : k ≠ e) (hkf : k ≠ f) (hef : e ≠ f)
    {i j : Fin 3} (hij : i ≠ j) (hi : 21 ≤ ∑ t, if P k t = i then w e t else 0) :
    ∑ t, (if P k t = j then w f t else 0) < 21 := by
  obtain ⟨l, hli, hlj, hl⟩ : ∃ l, l ≠ i ∧ l ≠ j ∧ ∀ m : Fin 3, m = i ∨ m = j ∨ m = l := by
    clear hi
    revert i j
    decide
  obtain ⟨g, hg⟩ := h.noAlloc fun t => if P k t = i then e else if P k t = j then f else k
  have hg3 : g = k ∨ g = e ∨ g = f := by
    clear hg hi
    revert k e f g
    decide
  rcases hg3 with rfl | rfl | rfl
  · exfalso
    have h22 := h.part g l
    refine absurd hg (not_lt.2 ?_)
    rw [show (21 : ℝ) = 22 - 1 by norm_num, ← h22]
    refine (sub_le_self _ zero_le_one).trans_eq (Finset.sum_congr rfl fun t _ => ?_)
    rcases hl (P g t) with ht | ht | ht <;>
      simp [ht, hli, hlj, hij.symm, hli.symm, hlj.symm, hke.symm, hkf.symm]
  · refine absurd hg (not_lt.2 (hi.trans_eq (Finset.sum_congr rfl fun t _ => ?_)))
    rcases hl (P k t) with ht | ht | ht <;>
      simp [ht, hli, hlj, hij.symm, hke, hef.symm]
  · refine lt_of_eq_of_lt (Finset.sum_congr rfl fun t _ => ?_) hg
    rcases hl (P k t) with ht | ht | ht <;>
      simp [ht, hli, hlj, hij, hij.symm, hkf, hef]

/-- Some bundle of any partition is worth at least `22`. -/
theorem Stuck.exists_le (h : Stuck w P) (k e : Fin 3) :
    ∃ i, 21 ≤ ∑ t, if P k t = i then w e t else 0 := by
  by_contra! hlt
  have hs := sum_sum_ite (P k) (w e)
  rw [h.total, Fin.sum_univ_three] at hs
  have h0 := hlt 0
  have h1 := hlt 1
  have h2 := hlt 2
  linarith

/-- The agents other than `k` accept only one of the bundles of the agent `k`, the same. -/
theorem Stuck.exists_first (h : Stuck w P) (k : Fin 3) :
    ∃ i, ∀ e, e ≠ k → ∀ j, j ≠ i → ∑ t, (if P k t = j then w e t else 0) < 21 := by
  obtain ⟨e, f, hke, hkf, hef, h3⟩ : ∃ e f : Fin 3, k ≠ e ∧ k ≠ f ∧ e ≠ f ∧
      ∀ g, g ≠ k → g = e ∨ g = f := by
    revert k
    decide
  obtain ⟨i, hi⟩ := h.exists_le k e
  obtain ⟨i', hi'⟩ := h.exists_le k f
  have hii : i' = i := by
    by_contra hne
    exact absurd hi' (not_le.2 (h.lt_of_le hke hkf hef (Ne.symm hne) hi))
  subst hii
  refine ⟨i', fun g hg j hj => ?_⟩
  rcases h3 g hg with rfl | rfl
  · exact h.lt_of_le hkf hke hef.symm hj.symm hi'
  · exact h.lt_of_le hke hkf hef hj.symm hi

/-- The same with the bundles renumbered. -/
theorem Stuck.renumber (h : Stuck w P) (p : Fin 3 → Equiv.Perm (Fin 3)) :
    Stuck w fun k t => p k (P k t) where
  nonneg := h.nonneg
  part k i := by simpa [Equiv.eq_symm_apply] using h.part k ((p k).symm i)
  noAlloc := h.noAlloc

/-- The value to the agent `k` of the bundle `0` of the agent `a`. -/
noncomputable def firstVal (w : Fin 3 → ι → ℝ) (P : Fin 3 → ι → Fin 3) (a k : Fin 3) : ℝ :=
  ∑ t, if P a t = 0 then w k t else 0

/-- The value to the agent `k` of what the bundles `0` of the agents `a` and `b` share. -/
noncomputable def overlapVal (w : Fin 3 → ι → ℝ) (P : Fin 3 → ι → Fin 3) (a b k : Fin 3) : ℝ :=
  ∑ t, if P a t = 0 ∧ P b t = 0 then w k t else 0

/-- The nine cells of the agents `σ 0` and `σ 1` are no `Obstruction`, so the cell in the bundles
`0` is not valuable. -/
theorem Stuck.corner_lt (h : Stuck w P)
    (hP : ∀ k e, e ≠ k → ∀ j, j ≠ 0 → ∑ t, (if P k t = j then w e t else 0) < 21)
    (σ : Equiv.Perm (Fin 3)) :
    2 * (overlapVal w P (σ 0) (σ 1) (σ 0) + overlapVal w P (σ 0) (σ 1) (σ 1) +
        overlapVal w P (σ 0) (σ 1) (σ 2)) <
      firstVal w P (σ 1) (σ 0) + firstVal w P (σ 0) (σ 1) + firstVal w P (σ 0) (σ 2) +
        firstVal w P (σ 1) (σ 2) - 88 := by
  by_contra! hc
  refine not_obstruction (V := fun k i j =>
    ∑ t, if P (σ 0) t = i ∧ P (σ 1) t = j then w (σ k) t else 0) ?_
  refine ⟨fun k i j => Finset.sum_nonneg fun t _ => ?_, fun i => ?_, fun j => ?_, ?_,
    fun k hk i hi => ?_, fun k hk j hj => ?_, fun A => ?_, ?_⟩
  · split_ifs
    exacts [h.nonneg _ _, le_rfl]
  · rw [sum_ite_and_right]
    exact h.part _ i
  · rw [sum_ite_and_left]
    exact h.part _ j
  · simp only [sum_ite_and_right]
    rw [sum_sum_ite]
    exact h.total _
  · rw [sum_ite_and_right]
    exact hP _ _ (σ.injective.ne hk) i hi
  · rw [sum_ite_and_left]
    exact hP _ _ (σ.injective.ne hk) j hj
  · obtain ⟨k, hk⟩ := h.noAlloc fun t => σ (A (P (σ 0) t) (P (σ 1) t))
    refine ⟨σ.symm k, lt_of_eq_of_lt ?_ hk⟩
    rw [sum_cells]
    simp [Equiv.eq_symm_apply]
  · rw [sum_ite_and_left, sum_ite_and_right, sum_ite_and_right, sum_ite_and_left]
    exact hc

/-- The three bundles `0` hold all the items at most once, but for their overlaps. -/
theorem Stuck.overlap (h : Stuck w P) (k : Fin 3) :
    firstVal w P 0 k + firstVal w P 1 k + firstVal w P 2 k ≤
      66 + overlapVal w P 0 1 k + overlapVal w P 0 2 k + overlapVal w P 1 2 k := by
  rw [← h.total k]
  simp only [firstVal, overlapVal, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  have := h.nonneg k t
  by_cases h0 : P 0 t = 0 <;> by_cases h1 : P 1 t = 0 <;> by_cases h2 : P 2 t = 0 <;>
    simp [h0, h1, h2] <;> linarith

theorem Stuck.false_of_first (h : Stuck w P)
    (hP : ∀ k e, e ≠ k → ∀ j, j ≠ 0 → ∑ t, (if P k t = j then w e t else 0) < 21) : False := by
  have c1 := h.corner_lt hP (Equiv.refl _)
  have c2 := h.corner_lt hP (Equiv.swap 1 2)
  have c3 := h.corner_lt hP (finRotate 3)
  have s0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have s1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have s2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  simp only [Equiv.refl_apply, s0, s1, s2, r0, r1, r2] at c1 c2 c3
  have o0 := h.overlap 0
  have o1 := h.overlap 1
  have o2 := h.overlap 2
  have p0 : firstVal w P 0 0 = 22 := h.part 0 0
  have p1 : firstVal w P 1 1 = 22 := h.part 1 0
  have p2 : firstVal w P 2 2 = 22 := h.part 2 0
  linarith

/-- Some allocation gives every agent `21`. -/
theorem not_stuck : ¬ Stuck w P := by
  intro h
  choose i hi using h.exists_first
  refine (h.renumber fun k => Equiv.swap (i k) 0).false_of_first fun k e he j hj => ?_
  have := hi k e he (Equiv.swap (i k) 0 j) fun hji => hj (by
    rw [Equiv.swap_apply_eq_iff] at hji
    simpa using hji)
  simpa [Equiv.swap_apply_eq_iff] using this

/-- Items with nonnegative values, and partitions in three bundles worth `22` to their owners, have
an allocation that gives every agent `21`. -/
theorem exists_alloc (hw : ∀ k t, 0 ≤ w k t)
    (hP : ∀ k i, ∑ t, (if P k t = i then w k t else 0) = 22) :
    ∃ A : ι → Fin 3, ∀ k, 21 ≤ ∑ t, if A t = k then w k t else 0 := by
  by_contra! h
  exact not_stuck ⟨hw, hP, h⟩

end Scaled

/-! ## Instances -/

/-- The maximin share is attained: some partition has three bundles worth at least that much. -/
theorem exists_partition (I : Instance 3) (k : Fin 3) :
    ∃ B : I.Partition, ∀ i, I.mms k ≤ ∑ j, if B j = i then I.value k j else 0 := by
  obtain ⟨B, hB⟩ := exists_eq_ciSup_of_finite
    (f := fun B : I.Partition => ⨅ i : Fin 3, I.bundleValue k (I.bundle B i))
  refine ⟨B, fun i => ?_⟩
  rw [Instance.mms, ← hB, ← Finset.sum_filter]
  exact ciInf_le (Set.finite_range _).bddBelow i

/-- Every instance with three agents and goods has a `21/22`-MMS allocation. An agent whose maximin
share is `0` is content with every bundle; three more items, which only such agents value, make
her bundles worth `22`. -/
theorem hasMMSAllocation (I : Instance 3) (hI : I.Valid) : I.HasMMSAllocation (21 / 22) := by
  choose B hB using exists_partition I
  set S : Fin 3 → Fin 3 → ℝ := fun k i => ∑ j, if B k j = i then I.value k j else 0 with hS
  have hmem (k i) : 0 ≤ S k i := Finset.sum_nonneg fun j _ => by
    split_ifs
    exacts [hI.value_nonneg k j, le_rfl]
  obtain ⟨A, hA⟩ := exists_alloc (ι := Fin I.numItems ⊕ Fin 3)
    (w := fun k => Sum.elim
      (fun j => if I.mms k ≤ 0 then 0 else I.value k j * (22 / S k (B k j)))
      fun _ => if I.mms k ≤ 0 then 22 else 0)
    (P := fun k => Sum.elim (B k) id)
    (by
      rintro k (j | i)
      · simp only [Sum.elim_inl]
        split_ifs
        exacts [le_rfl, mul_nonneg (hI.value_nonneg k j) (div_nonneg (by norm_num) (hmem _ _))]
      · simp only [Sum.elim_inr]
        split_ifs <;> norm_num)
    (by
      intro k i
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, id]
      by_cases hk : I.mms k ≤ 0
      · simp [hk]
      · have hpos : 0 < S k i := (not_le.1 hk).trans_le (hB k i)
        have : ∀ j, (if B k j = i then I.value k j * (22 / S k (B k j)) else 0) =
            (if B k j = i then I.value k j else 0) * (22 / S k i) := fun j => by
          split_ifs with hj
          · rw [hj]
          · rw [zero_mul]
        simp only [hk, ite_false, ite_self, Finset.sum_const_zero, add_zero, this]
        rw [← Finset.sum_mul]
        exact mul_div_cancel₀ _ hpos.ne')
  refine ⟨fun j => A (Sum.inl j), fun k => ?_⟩
  have hk := hA k
  rw [Fintype.sum_sum_type] at hk
  simp only [Sum.elim_inl, Sum.elim_inr] at hk
  rw [Instance.bundleValue, Instance.bundle, Finset.sum_filter]
  by_cases hm : I.mms k ≤ 0
  · refine (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hm).trans
      (Finset.sum_nonneg fun j _ => ?_)
    split_ifs
    exacts [hI.value_nonneg k j, le_rfl]
  · simp only [hm, ite_false, ite_self, Finset.sum_const_zero, add_zero] at hk
    have hpos := not_le.1 hm
    have hle : ∑ j, (if A (Sum.inl j) = k then I.value k j * (22 / S k (B k j)) else 0) ≤
        (∑ j, if A (Sum.inl j) = k then I.value k j else 0) * (22 / I.mms k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hpos (hB k _))
          (hI.value_nonneg k j)
      · rw [zero_mul]
    have h21 := hk.trans hle
    rw [mul_div_assoc', le_div_iff₀ hpos] at h21
    linarith

theorem solution : Stmt_solution := by
  refine ⟨⟨⟨0, fun _ _ => 0⟩, ⟨fun _ _ => le_rfl⟩, trivial⟩, ?_, fun I hI _ h => h ?_⟩
  · norm_num [Challenges.MmsThreeAgentsGoods.upperBaseline]
  · have := hasMMSAllocation I hI
    norm_num
    exact this

end LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over22
