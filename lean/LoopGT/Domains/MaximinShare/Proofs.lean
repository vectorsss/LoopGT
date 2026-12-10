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

theorem fewItems : Stmt_fewItems := by
  sorry

theorem allButOneSame : Stmt_allButOneSame := by
  sorry

theorem nineItems : Stmt_nineItems := by
  sorry

theorem nineItemsGap : Stmt_nineItemsGap := by
  sorry

theorem exceedsGapMonotone : Stmt_exceedsGapMonotone := by
  sorry

end LoopGT.MaximinShare
