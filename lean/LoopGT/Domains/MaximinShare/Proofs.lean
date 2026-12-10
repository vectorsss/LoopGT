module

public import LoopGT.Domains.MaximinShare.Statements

/-!
# Domain `maximin_share`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`, which also gives the
sources cited here. Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.MaximinShare

/-- The instance with three agents and no items. -/
def emptyInstance : Instance 3 where
  numItems := 0
  value _ _ := 0

theorem emptyInstance_valid : emptyInstance.Valid := ⟨fun _ _ => le_rfl⟩

theorem familyNonempty : Stmt_nonempty :=
  ⟨emptyInstance, emptyInstance_valid, trivial⟩

namespace Instance

/-- For three agents the maximin share is attained: it is the largest `x` for which some partition
has three bundles worth at least `x`. -/
theorem isGreatest_mms (I : Instance 3) (i : Fin 3) :
    IsGreatest {x : ℝ | ∃ B : I.Partition, ∀ k, x ≤ I.bundleValue i (I.bundle B k)}
      (I.mms i) := by
  constructor
  · obtain ⟨B, hB⟩ := exists_eq_ciSup_of_finite
      (f := fun B : I.Partition => ⨅ k : Fin 3, I.bundleValue i (I.bundle B k))
    refine ⟨B, fun k => ?_⟩
    rw [mms, ← hB]
    exact ciInf_le (Set.finite_range _).bddBelow k
  · rintro x ⟨B, hB⟩
    exact (le_ciInf hB).trans
      (le_ciSup (f := fun B : I.Partition => ⨅ k : Fin 3, I.bundleValue i (I.bundle B k))
        (Set.finite_range _).bddAbove B)

end Instance

theorem mmsIsGreatest : Stmt_mmsIsGreatest :=
  ⟨familyNonempty, fun I _ _ => Instance.isGreatest_mms I⟩

namespace Instance

/-- The values of the bundles of a partition sum to the value of all the items. -/
theorem sum_bundleValue {n : ℕ} (I : Instance n) (i : Fin n) (B : I.Partition) :
    ∑ k, I.bundleValue i (I.bundle B k) = I.bundleValue i Finset.univ :=
  Finset.sum_fiberwise Finset.univ B (I.value i)

/-- For three agents the maximin share is at most a third of the value of all the items. -/
theorem mms_le_proportional (I : Instance 3) (i : Fin 3) :
    I.mms i ≤ I.bundleValue i Finset.univ / 3 := by
  obtain ⟨B, hB⟩ := (I.isGreatest_mms i).1
  have hsum := I.sum_bundleValue i B
  rw [Fin.sum_univ_three] at hsum
  linarith [hB 0, hB 1, hB 2]

end Instance

theorem mmsLeProportional : Stmt_mmsLeProportional :=
  ⟨familyNonempty, fun I _ _ => Instance.mms_le_proportional I⟩

namespace Instance

/-- A set of goods has a nonnegative value. -/
theorem Valid.bundleValue_nonneg {n : ℕ} {I : Instance n} (hI : I.Valid) (i : Fin n)
    (S : Finset (Fin I.numItems)) : 0 ≤ I.bundleValue i S :=
  Finset.sum_nonneg fun j _ => hI.value_nonneg i j

/-- The maximin share for goods is nonnegative. -/
theorem Valid.mms_nonneg {I : Instance 3} (hI : I.Valid) (i : Fin 3) : 0 ≤ I.mms i :=
  (I.isGreatest_mms i).2 ⟨fun _ => 0, fun _ => hI.bundleValue_nonneg i _⟩

/-- With fewer than three items every maximin share is `0`. -/
theorem Valid.mms_eq_zero {I : Instance 3} (hI : I.Valid) (hm : I.numItems < 3) (i : Fin 3) :
    I.mms i = 0 := by
  refine le_antisymm ?_ (hI.mms_nonneg i)
  obtain ⟨B, hB⟩ := (I.isGreatest_mms i).1
  have hB' : ¬ Function.Surjective B := fun h => by
    have := Fintype.card_le_of_surjective B h
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨k, hk⟩ := not_forall.1 hB'
  have hempty : I.bundle B k = ∅ :=
    Finset.filter_eq_empty_iff.2 fun j _ hj => hk ⟨j, hj⟩
  simpa [hempty, bundleValue] using hB k

end Instance

theorem fewItems : Stmt_fewItems := by
  refine ⟨⟨emptyInstance, emptyInstance_valid, by simp [emptyInstance]⟩, fun I hI hm => ?_⟩
  have h0 : ∀ i, Instance.mms I i = 0 := Instance.Valid.mms_eq_zero hI hm
  refine ⟨h0, fun r => ⟨fun _ => 0, fun i => ?_⟩⟩
  rw [h0 i, mul_zero]
  exact Instance.Valid.bundleValue_nonneg hI i _

theorem allButOneSame : Stmt_allButOneSame := by
  refine ⟨⟨emptyInstance, emptyInstance_valid, 0, fun _ _ _ _ => rfl⟩, fun (I : Instance 3) _ => ?_⟩
  rintro ⟨a, ha⟩
  -- `B` is a maximin partition of an agent `b ≠ a`, and `k` is the bundle that `a` likes best.
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨B, hB⟩ := (I.isGreatest_mms b).1
  obtain ⟨k, hk⟩ := Finite.exists_max fun k => I.bundleValue a (I.bundle B k)
  -- The agent `a` gets the bundle `k`, and the agent `k` the bundle `a`.
  have hbundle : ∀ i, I.bundle (fun j => Equiv.swap a k (B j)) i =
      I.bundle B (Equiv.swap a k i) := fun i => by
    ext j
    simp [Instance.bundle, Equiv.swap_apply_eq_iff]
  refine ⟨fun j => Equiv.swap a k (B j), fun i => ?_⟩
  rw [one_mul, hbundle]
  by_cases hi : i = a
  · subst hi
    rw [Equiv.swap_apply_left]
    have hsum := I.sum_bundleValue i B
    rw [Fin.sum_univ_three] at hsum
    linarith [hk 0, hk 1, hk 2, I.mms_le_proportional i]
  · have hv : I.value i = I.value b := ha i b hi hb
    have hbv : ∀ S, I.bundleValue i S = I.bundleValue b S := fun S => by
      simp only [Instance.bundleValue, hv]
    have hm : I.mms i = I.mms b := by simp only [Instance.mms, hbv]
    rw [hm, hbv]
    exact hB _

/-- The values of [FST21], Section 2: the agents `R`, `C` and `U` are `0`, `1` and `2`, and the
items `e_1, ..., e_9` are `0, ..., 8`. -/
def nineValue : Fin 3 → Fin 9 → ℕ :=
  ![![1, 16, 23, 26, 4, 10, 12, 19, 9],
    ![1, 16, 22, 26, 4, 9, 13, 20, 9],
    ![1, 15, 23, 25, 4, 10, 13, 20, 9]]

/-- The instance of [FST21], Section 2, with nine items. -/
def nineInstance : Instance 3 where
  numItems := 9
  value i j := nineValue i j

theorem nineInstance_valid : nineInstance.Valid := ⟨fun _ _ => Nat.cast_nonneg _⟩

/-- The value of a bundle of `nineInstance`, as a natural number. -/
theorem nineInstance_bundleValue (i k : Fin 3) (B : Fin 9 → Fin 3) :
    nineInstance.bundleValue i (nineInstance.bundle B k) =
      ((∑ j, if B j = k then nineValue i j else 0 : ℕ) : ℝ) := by
  rw [← Finset.sum_filter, Nat.cast_sum]
  rfl

/-- A maximin partition of each agent of `nineInstance`: the rows for `R`, the columns for `C`, and
`e_2 e_4`, `e_3 e_5 e_7`, `e_1 e_6 e_8 e_9` for `U`. -/
def ninePartition : Fin 3 → Fin 9 → Fin 3 :=
  ![![0, 0, 0, 1, 1, 1, 2, 2, 2],
    ![0, 1, 2, 0, 1, 2, 0, 1, 2],
    ![2, 0, 1, 0, 1, 2, 1, 2, 2]]

theorem nineInstance_mms (i : Fin 3) : nineInstance.mms i = 40 := by
  refine le_antisymm ((nineInstance.mms_le_proportional i).trans ?_)
    ((nineInstance.isGreatest_mms i).2 ⟨ninePartition i, fun k => ?_⟩)
  · have h : nineInstance.bundleValue i Finset.univ = ((∑ j, nineValue i j : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      rfl
    rw [h, show ∑ j, nineValue i j = 120 by clear h; revert i; decide +kernel]
    norm_num
  · have h : 40 ≤ ∑ j, if ninePartition i j = k then nineValue i j else 0 := by
      revert i k; decide +kernel
    rw [nineInstance_bundleValue]
    exact_mod_cast h

/-- In every allocation of `nineInstance` some agent receives at most `39`: the check of the `3^9`
allocations, where `a₀, ..., a₈` are the agents who receive the items. -/
theorem nine_check : ∀ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : Fin 3,
    ((if a₀ = 0 then 1 else 0) + (if a₁ = 0 then 16 else 0) + (if a₂ = 0 then 23 else 0) +
      (if a₃ = 0 then 26 else 0) + (if a₄ = 0 then 4 else 0) + (if a₅ = 0 then 10 else 0) +
      (if a₆ = 0 then 12 else 0) + (if a₇ = 0 then 19 else 0) + (if a₈ = 0 then 9 else 0) ≤ 39) ∨
    ((if a₀ = 1 then 1 else 0) + (if a₁ = 1 then 16 else 0) + (if a₂ = 1 then 22 else 0) +
      (if a₃ = 1 then 26 else 0) + (if a₄ = 1 then 4 else 0) + (if a₅ = 1 then 9 else 0) +
      (if a₆ = 1 then 13 else 0) + (if a₇ = 1 then 20 else 0) + (if a₈ = 1 then 9 else 0) ≤ 39) ∨
    ((if a₀ = 2 then 1 else 0) + (if a₁ = 2 then 15 else 0) + (if a₂ = 2 then 23 else 0) +
      (if a₃ = 2 then 25 else 0) + (if a₄ = 2 then 4 else 0) + (if a₅ = 2 then 10 else 0) +
      (if a₆ = 2 then 13 else 0) + (if a₇ = 2 then 20 else 0) + (if a₈ = 2 then 9 else 0) ≤ 39) :=
  by decide +kernel

theorem nine_exists_le (A : Fin 9 → Fin 3) :
    ∃ i, (∑ j, if A j = i then nineValue i j else 0) ≤ 39 := by
  rcases nine_check (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) (A 6) (A 7) (A 8) with h | h | h
  · exact ⟨0, by simpa [Fin.sum_univ_succ, nineValue, add_assoc] using h⟩
  · exact ⟨1, by simpa [Fin.sum_univ_succ, nineValue, add_assoc] using h⟩
  · exact ⟨2, by simpa [Fin.sum_univ_succ, nineValue, add_assoc] using h⟩

theorem nineInstance_not_hasMMSAllocation {r : ℝ} (hr : 39 / 40 < r) :
    ¬ nineInstance.HasMMSAllocation r := by
  rintro ⟨A, hA⟩
  obtain ⟨i, hi⟩ := nine_exists_le A
  have h := hA i
  rw [nineInstance_mms, nineInstance_bundleValue i i A] at h
  have hi' : ((∑ j, if A j = i then nineValue i j else 0 : ℕ) : ℝ) ≤ 39 := by exact_mod_cast hi
  linarith [h.trans hi']

/-- `nineInstance` has a `39/40`-MMS allocation: `e_1 e_2 e_3 e_5` to `R`, `e_4 e_7` to `C` and
`e_6 e_8 e_9` to `U`. -/
theorem nineInstance_hasMMSAllocation : nineInstance.HasMMSAllocation (39 / 40) := by
  refine ⟨(![0, 0, 0, 1, 0, 2, 1, 2, 2] : Fin 9 → Fin 3), fun i => ?_⟩
  have h : 39 ≤ ∑ j, if (![0, 0, 0, 1, 0, 2, 1, 2, 2] : Fin 9 → Fin 3) j = i
      then nineValue i j else 0 := by
    revert i; decide +kernel
  rw [nineInstance_mms, nineInstance_bundleValue i i ![0, 0, 0, 1, 0, 2, 1, 2, 2]]
  have h' : (39 : ℝ) ≤ ((∑ j, if (![0, 0, 0, 1, 0, 2, 1, 2, 2] : Fin 9 → Fin 3) j = i
      then nineValue i j else 0 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

theorem nineItems : Stmt_nineItems :=
  ⟨nineInstance, nineInstance_valid, rfl, nineInstance_mms, nineInstance_hasMMSAllocation,
    fun _ => nineInstance_not_hasMMSAllocation⟩

theorem nineItemsGap : Stmt_nineItemsGap := fun b hb =>
  ⟨nineInstance, nineInstance_valid, rfl,
    nineInstance_not_hasMMSAllocation (by linarith)⟩

theorem exceedsGapMonotone : Stmt_exceedsGapMonotone := by
  refine ⟨familyNonempty, fun (I : Instance 3) hI _ δ δ' hδ h => ?_⟩
  rintro ⟨A, hA⟩
  refine h ⟨A, fun i => (mul_le_mul_of_nonneg_right ?_ ?_).trans (hA i)⟩
  · linarith
  · exact Instance.Valid.mms_nonneg hI i

end LoopGT.MaximinShare
