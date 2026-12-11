module

public import LoopGT.Domains.MaximinShare.Claims.MmsThreeAgentsGoodsUpper1Over25
public import LoopGT.Domains.MaximinShare.Claims.MmsThreeAgentsGoodsUpper1Over25.Cores

/-!
# Solution `mms_three_agents_goods_upper_1_over_25`: proof

Every instance with three agents and goods has a `24/25`-MMS allocation. Scale the values so that
every bundle of the maximin partition `P k` of the agent `k` is worth `25` to `k`, and suppose that
no allocation gives every agent `24`.

1. `Stuck.exists_first`: if the agents other than `k` accepted different bundles of `P k`, then `k`
   could take the third. So they accept the same bundle of `P k`, and no other. Number it `0`.
2. `First.pairState`: take the partitions of two agents, which cut the items into nine cells, and
   all three agents. A case tree that the kernel checks shows that the cell in the two bundles `0`
   is worth little to the three agents together, or that the nine cells have one of three patterns,
   where almost every bundle of cells is either accepted or not by each agent.
3. `not_first`: combine what step 2 says of the three pairs of agents, on the 27 cells of all three
   partitions. If no pair has a pattern, the bundles `0` overlap too little, as each is worth
   `25` to one agent and more than `27` to the others, while all items are worth `75`. Every other
   combination has a case tree of its own, up to the numbers of agents and bundles.

`Check.lean` says what a case tree is and why one that the kernel accepts proves what it says.
-/

@[expose] public section

namespace LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over25

section Scaled

variable {ι : Type} [Fintype ι] {w : Fin 3 → ι → ℝ} {P : Fin 3 → ι → Fin 3}

/-- Some allocation gives every agent `24`. -/
theorem not_stuck : ¬ Stuck w P := by
  intro h
  choose i hi using h.exists_first
  refine not_first (w := w) (P := fun k t => Equiv.swap (i k) 0 (P k t))
    ⟨h.renumber (Equiv.refl _) fun k => Equiv.swap (i k) 0, fun k e he j hj => ?_⟩
  have := hi k e he (Equiv.swap (i k) 0 j) fun hji => hj (by
    rw [Equiv.swap_apply_eq_iff] at hji
    simpa using hji)
  simpa [Equiv.swap_apply_eq_iff] using this

/-- Items with nonnegative values, and partitions in three bundles worth `25` to their owners, have
an allocation that gives every agent `24`. -/
theorem exists_alloc (hw : ∀ k t, 0 ≤ w k t)
    (hP : ∀ k i, ∑ t, (if P k t = i then w k t else 0) = 25) :
    ∃ A : ι → Fin 3, ∀ k, 24 ≤ ∑ t, if A t = k then w k t else 0 := by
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

/-- Every instance with three agents and goods has a `24/25`-MMS allocation. An agent whose maximin
share is `0` is content with every bundle; three more items, which only such agents value, make
her bundles worth `25`. -/
theorem hasMMSAllocation (I : Instance 3) (hI : I.Valid) : I.HasMMSAllocation (24 / 25) := by
  choose B hB using exists_partition I
  set S : Fin 3 → Fin 3 → ℝ := fun k i => ∑ j, if B k j = i then I.value k j else 0 with hS
  have hmem (k i) : 0 ≤ S k i := Finset.sum_nonneg fun j _ => by
    split_ifs
    exacts [hI.value_nonneg k j, le_rfl]
  obtain ⟨A, hA⟩ := exists_alloc (ι := Fin I.numItems ⊕ Fin 3)
    (w := fun k => Sum.elim
      (fun j => if I.mms k ≤ 0 then 0 else I.value k j * (25 / S k (B k j)))
      fun _ => if I.mms k ≤ 0 then 25 else 0)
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
        have : ∀ j, (if B k j = i then I.value k j * (25 / S k (B k j)) else 0) =
            (if B k j = i then I.value k j else 0) * (25 / S k i) := fun j => by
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
    have hle : ∑ j, (if A (Sum.inl j) = k then I.value k j * (25 / S k (B k j)) else 0) ≤
        (∑ j, if A (Sum.inl j) = k then I.value k j else 0) * (25 / I.mms k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hpos (hB k _))
          (hI.value_nonneg k j)
      · rw [zero_mul]
    have h23 := hk.trans hle
    rw [mul_div_assoc', le_div_iff₀ hpos] at h23
    linarith

theorem solution : Stmt_solution := by
  refine ⟨⟨⟨0, fun _ _ => 0⟩, ⟨fun _ _ => le_rfl⟩, trivial⟩, ?_, fun I hI _ h => h ?_⟩
  · norm_num [Challenges.MmsThreeAgentsGoods.upperBaseline]
  · have := hasMMSAllocation I hI
    norm_num
    exact this

end LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over25
