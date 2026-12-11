module

public import LoopGT.Domains.BudgetAggregation.Lemmas.Dictatorship

/-!
# Domain `budget_aggregation`: fairness at profiles of two unit vectors

At a single-minded profile, sign proportionality and single-minded positive share exclude that the
outcome is the report of one voter: the first wherever another voter reports another project, the
second if the outcome is the worst one for another voter.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation

namespace Environment

variable {E : Environment} {A : E.Mechanism}

theorem block_singleMinded (S : Finset (Fin E.numVoters)) (j k : Fin E.numProjects) :
    E.SingleMinded (E.block S (unitDivision j) (unitDivision k)) := by
  intro i
  rcases block_eq_or S (unitDivision j) (unitDivision k) i with h | h
  · exact ⟨j, h⟩
  · exact ⟨k, h⟩

/-- Under sign proportionality, no project gets the whole budget if a voter wants another one. -/
theorem SignProportional.ne_unitDivision (hA : E.SignProportional A) {P : E.Profile}
    (hP : E.SingleMinded P) {i : Fin E.numVoters} {j k : Fin E.numProjects}
    (hi : P i = unitDivision j) (hjk : j ≠ k) : A P ≠ unitDivision k := by
  intro h
  have hpos : 0 < ∑ l, (P l).share j := by
    refine Finset.sum_pos' (fun l _ => (P l).share_nonneg j) ⟨i, Finset.mem_univ i, ?_⟩
    rw [hi]
    simp [unitDivision]
  have h0 := hA P hP j hpos
  rw [h] at h0
  simp [unitDivision, hjk] at h0

/-- Some unit vector is a worst division for a voter. -/
theorem exists_worst (hE : E.Valid) (p : Division E.numProjects) :
    ∃ k, ∀ q, E.disutility p q ≤ E.disutility p (unitDivision k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => E.disutility p (unitDivision k)) ⟨⟨0, hE.numProjects_pos⟩, Finset.mem_univ _⟩
  refine ⟨k, fun q => ?_⟩
  have hq : p.diff q = ∑ l, q.share l • p.diff (unitDivision l) := by
    ext j
    simp [Division.diff, unitDivision, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, q.sum_share]
  calc E.disutility p q = E.norm (∑ l, q.share l • p.diff (unitDivision l)) := by
        rw [disutility, hq]
    _ ≤ ∑ l, E.norm (q.share l • p.diff (unitDivision l)) :=
        Finset.le_sum_of_subadditive E.norm (map_zero E.norm).le (map_add_le_add E.norm) _ _
    _ = ∑ l, q.share l * E.disutility p (unitDivision l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul_eq_mul, Real.norm_of_nonneg (q.share_nonneg l)]
        rfl
    _ ≤ ∑ l, q.share l * E.disutility p (unitDivision k) :=
        Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (hk l (Finset.mem_univ l)) (q.share_nonneg l)
    _ = E.disutility p (unitDivision k) := by
        rw [← Finset.sum_mul, q.sum_share, one_mul]

/-- Under single-minded positive share, the outcome is the worst division of no voter. -/
theorem SingleMindedPositiveShare.ne_worst (hA : E.SingleMindedPositiveShare A) {P : E.Profile}
    (hP : E.SingleMinded P) {i : Fin E.numVoters} {p w : Division E.numProjects} (hi : P i = p)
    (hw : ∀ q, E.disutility p q ≤ E.disutility p w) : A P ≠ w := by
  intro h
  obtain ⟨q, hq⟩ := hA P hP i
  rw [h, hi] at hq
  exact absurd hq (not_lt.mpr (hw q))

/-! ## Two blocks -/

/-- If one of two blocks, each with a voter, dictates, the mechanism is not sign proportional. -/
theorem SignProportional.not_block_dictatorship (hA : E.SignProportional A)
    (hm : 2 ≤ E.numProjects) {S : Finset (Fin E.numVoters)} {v w : Fin E.numVoters} (hv : v ∈ S)
    (hw : w ∉ S) : ¬ ((∀ p q, A (E.block S p q) = p) ∨ ∀ p q, A (E.block S p q) = q) := by
  let a : Fin E.numProjects := ⟨0, by omega⟩
  let b : Fin E.numProjects := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hP := block_singleMinded S a b
  rintro (h | h)
  · exact hA.ne_unitDivision hP (i := w) (by simp [block, hw]) hab.symm (h _ _)
  · exact hA.ne_unitDivision hP (i := v) (by simp [block, hv]) hab (h _ _)

/-- If one of two blocks, each with a voter, dictates, the mechanism does not satisfy single-minded
positive share. -/
theorem SingleMindedPositiveShare.not_block_dictatorship (hA : E.SingleMindedPositiveShare A)
    (hE : E.Valid) {S : Finset (Fin E.numVoters)} {v w : Fin E.numVoters} (hv : v ∈ S)
    (hw : w ∉ S) : ¬ ((∀ p q, A (E.block S p q) = p) ∨ ∀ p q, A (E.block S p q) = q) := by
  let a : Fin E.numProjects := ⟨0, hE.numProjects_pos⟩
  obtain ⟨k, hk⟩ := exists_worst hE (unitDivision a)
  rintro (h | h)
  · exact hA.ne_worst (block_singleMinded S k a) (i := w) (by simp [block, hw]) hk (h _ _)
  · exact hA.ne_worst (block_singleMinded S a k) (i := v) (by simp [block, hv]) hk (h _ _)

/-- [BXL27], Theorem 1. -/
theorem StrategyProof.not_signProportional (hA : E.StrategyProof A) (hV : E.Valid)
    (hE : E.StrictlyConvex) (hP : E.ParetoEfficient A) (hm : 3 ≤ E.numProjects)
    (hn : 2 ≤ E.numVoters) : ¬ E.SignProportional A := by
  have : Nontrivial (Fin E.numVoters) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨v, w, hvw⟩ := exists_pair_ne (Fin E.numVoters)
  exact fun hS => hS.not_block_dictatorship (by omega) (Finset.mem_singleton_self v)
    (w := w) (by simpa using hvw.symm) (hA.block_dictatorship_of_paretoEfficient hV hE hP hm {v})

/-- [BXL27], Corollary 4. -/
theorem StrategyProof.not_singleMindedPositiveShare (hA : E.StrategyProof A) (hV : E.Valid)
    (hE : E.StrictlyConvex) (hP : E.ParetoEfficient A) (hm : 3 ≤ E.numProjects)
    (hn : 2 ≤ E.numVoters) : ¬ E.SingleMindedPositiveShare A := by
  have : Nontrivial (Fin E.numVoters) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨v, w, hvw⟩ := exists_pair_ne (Fin E.numVoters)
  exact fun hS => hS.not_block_dictatorship hV (Finset.mem_singleton_self v)
    (w := w) (by simpa using hvw.symm) (hA.block_dictatorship_of_paretoEfficient hV hE hP hm {v})

/-- A dictator dictates as a block of one voter. -/
theorem Dictatorship.exists_block (hA : E.Dictatorship A) (hn : 2 ≤ E.numVoters) :
    ∃ (D w : Fin E.numVoters), w ∉ ({D} : Finset (Fin E.numVoters)) ∧
      ∀ p q, A (E.block {D} p q) = p := by
  obtain ⟨D, hD⟩ := hA
  have : Nontrivial (Fin E.numVoters) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨w, hw⟩ := exists_ne D
  exact ⟨D, w, by simpa using hw, fun p q => by simp [hD, block]⟩

/-- A dictatorship over at least two voters is not sign proportional. -/
theorem Dictatorship.not_signProportional (hA : E.Dictatorship A) (hm : 2 ≤ E.numProjects)
    (hn : 2 ≤ E.numVoters) : ¬ E.SignProportional A := by
  obtain ⟨D, w, hw, h⟩ := hA.exists_block hn
  exact fun hS => hS.not_block_dictatorship hm (Finset.mem_singleton_self D) hw (Or.inl h)

/-- A dictatorship over at least two voters does not satisfy single-minded positive share. -/
theorem Dictatorship.not_singleMindedPositiveShare (hA : E.Dictatorship A) (hE : E.Valid)
    (hn : 2 ≤ E.numVoters) : ¬ E.SingleMindedPositiveShare A := by
  obtain ⟨D, w, hw, h⟩ := hA.exists_block hn
  exact fun hS => hS.not_block_dictatorship hE (Finset.mem_singleton_self D) hw (Or.inl h)

/-- A dictatorship over at least two voters is not anonymous. -/
theorem Dictatorship.not_anonymous (hA : E.Dictatorship A) (hm : 2 ≤ E.numProjects)
    (hn : 2 ≤ E.numVoters) : ¬ E.Anonymous A := by
  obtain ⟨D, w, hw, h⟩ := hA.exists_block hn
  obtain ⟨D', hD'⟩ := hA
  intro hS
  let a : Fin E.numProjects := ⟨0, by omega⟩
  let b : Fin E.numProjects := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have h1 := hS (E.block {D} (unitDivision a) (unitDivision b)) (Equiv.swap D' w)
  rw [h, hD'] at h1
  have h2 : E.block {D} (unitDivision a) (unitDivision b) (Equiv.swap D' w D') =
      unitDivision b := by
    rw [Equiv.swap_apply_left]
    simp only [block, hw]
    rfl
  rw [h2] at h1
  have h3 := congrFun (congrArg Division.share h1) a
  simp [unitDivision, hab] at h3

end Environment

end LoopGT.BudgetAggregation
