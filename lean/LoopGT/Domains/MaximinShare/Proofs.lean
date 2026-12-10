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
  sorry

theorem nineItems : Stmt_nineItems := by
  sorry

theorem nineItemsGap : Stmt_nineItemsGap := by
  sorry

theorem exceedsGapMonotone : Stmt_exceedsGapMonotone := by
  sorry

end LoopGT.MaximinShare
