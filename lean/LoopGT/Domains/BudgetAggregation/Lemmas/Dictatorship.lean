module

public import LoopGT.Domains.BudgetAggregation.Lemmas.TwoVoters

/-!
# Domain `budget_aggregation`: dictatorship

From two reports to any number of voters: at the profiles in which a coalition reports one
division and all other voters another, one of the two reports always wins; and a unanimous and
weakly group strategy-proof mechanism is a dictatorship ([BXL27], Proposition 1).
-/

@[expose] public section

namespace LoopGT.BudgetAggregation

namespace Environment

variable {E : Environment} {A : E.Mechanism}

/-! ## Strategy-proofness for several voters with one ideal division -/

/-- Under a strategy-proof mechanism, voters who all have the ideal division `p` do not gain by a
joint misreport. -/
theorem StrategyProof.le_of_agree (hA : E.StrategyProof A) {P P' : E.Profile}
    {p : Division E.numProjects} (h : ∀ i, P i = P' i ∨ P i = p) :
    E.disutility p (A P) ≤ E.disutility p (A P') := by
  have key : ∀ S : Finset (Fin E.numVoters),
      E.disutility p (A P) ≤ E.disutility p (A (E.jointReport P S P')) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : E.jointReport P ∅ P' = P := by
        ext k : 1
        simp [jointReport]
      rw [h0]
    | insert a S ha ih =>
      have hQ : E.jointReport P (insert a S) P' =
          Function.update (E.jointReport P S P') a (P' a) := by
        ext k : 1
        by_cases hk : k = a
        · subst hk
          simp [jointReport]
        · simp [jointReport, hk]
      have hQa : E.jointReport P S P' a = P a := by simp [jointReport, ha]
      rw [hQ]
      rcases h a with h' | h'
      · rw [← h', ← hQa, Function.update_eq_self]
        exact ih
      · have h2 := hA (E.jointReport P S P') a (P' a)
        rw [hQa, h'] at h2
        exact ih.trans h2
  have h := key Finset.univ
  rwa [jointReport_univ] at h

/-- A strategy-proof mechanism at profiles with two variable reports, `p` and `q`, whose outcome is
on the segment between them. -/
theorem StrategyProof.twoReports (hA : E.StrategyProof A)
    (g : Division E.numProjects → Division E.numProjects → E.Profile)
    (hg : ∀ i, (∀ p q, g p q i = p) ∨ (∀ p q, g p q i = q) ∨ ∃ r, ∀ p q, g p q i = r)
    (hseg : ∀ p q, (A (g p q)).share ∈ segment ℝ p.share q.share) :
    E.TwoReports fun p q => A (g p q) where
  mem_segment := hseg
  left p p' q := hA.le_of_agree fun i => by
    rcases hg i with h | h | ⟨r, h⟩
    · exact Or.inr (h p q)
    · exact Or.inl (by rw [h, h])
    · exact Or.inl (by rw [h, h])
  right p q q' := hA.le_of_agree fun i => by
    rcases hg i with h | h | ⟨r, h⟩
    · exact Or.inl (by rw [h, h])
    · exact Or.inr (h p q)
    · exact Or.inl (by rw [h, h])

/-! ## Two blocks -/

/-- The profile in which the voters in `S` report `p` and all others `q`. -/
def block (E : Environment) (S : Finset (Fin E.numVoters)) (p q : Division E.numProjects) :
    E.Profile :=
  fun i => if i ∈ S then p else q

theorem block_eq_or (S : Finset (Fin E.numVoters)) (p q : Division E.numProjects)
    (i : Fin E.numVoters) : E.block S p q i = p ∨ E.block S p q i = q := by
  by_cases h : i ∈ S <;> simp [block, h]

theorem StrategyProof.block_dictatorship (hA : E.StrategyProof A) (hV : E.Valid)
    (hm : 3 ≤ E.numProjects) (S : Finset (Fin E.numVoters))
    (hseg : ∀ p q, (A (E.block S p q)).share ∈ segment ℝ p.share q.share) :
    (∀ p q, A (E.block S p q) = p) ∨ ∀ p q, A (E.block S p q) = q := by
  refine (hA.twoReports (E.block S) (fun i => ?_) hseg).dictatorship hV hm
  by_cases h : i ∈ S
  · exact Or.inl fun p q => by simp [block, h]
  · exact Or.inr (Or.inl fun p q => by simp [block, h])

/-- For a unanimous and weakly group strategy-proof mechanism one of two blocks dictates. -/
theorem WeaklyGroupStrategyProof.block_dictatorship (hA : E.WeaklyGroupStrategyProof A)
    (hV : E.Valid) (hE : E.StrictlyConvex) (hU : E.Unanimous A) (hm : 3 ≤ E.numProjects)
    (S : Finset (Fin E.numVoters)) :
    (∀ p q, A (E.block S p q) = p) ∨ ∀ p q, A (E.block S p q) = q := by
  refine hA.strategyProof.block_dictatorship hV hm S fun p q =>
    hA.mem_segment hV hE (S := Finset.univ) ⟨⟨0, hV.numVoters_pos⟩, Finset.mem_univ _⟩
      (fun k _ => block_eq_or S p q k) fun z => ?_
  rw [jointReport_univ]
  exact hU z

/-- For a strategy-proof and Pareto efficient mechanism one of two blocks dictates. -/
theorem StrategyProof.block_dictatorship_of_paretoEfficient (hA : E.StrategyProof A)
    (hV : E.Valid) (hE : E.StrictlyConvex) (hP : E.ParetoEfficient A) (hm : 3 ≤ E.numProjects)
    (S : Finset (Fin E.numVoters)) :
    (∀ p q, A (E.block S p q) = p) ∨ ∀ p q, A (E.block S p q) = q := by
  refine hA.block_dictatorship hV hm S fun p q => ?_
  by_contra hx
  obtain ⟨z, hp, hq⟩ := hE.exists_better hV hx
  have hlt : ∀ i, E.disutility (E.block S p q i) z <
      E.disutility (E.block S p q i) (A (E.block S p q)) := by
    intro i
    rcases block_eq_or S p q i with h | h <;> rw [h]
    · exact hp
    · exact hq
  exact hP (E.block S p q) ⟨z, fun i => (hlt i).le, ⟨0, hV.numVoters_pos⟩, hlt _⟩

/-! ## The dictator -/

/-- If some coalition dictates as a block, so does one voter. -/
theorem WeaklyGroupStrategyProof.exists_voter (hA : E.WeaklyGroupStrategyProof A) (hV : E.Valid)
    (hE : E.StrictlyConvex) (hU : E.Unanimous A) (hm : 3 ≤ E.numProjects)
    (S : Finset (Fin E.numVoters)) (hS : ∀ p q, A (E.block S p q) = p) :
    ∃ D, ∀ p q, A (E.block {D} p q) = p := by
  obtain ⟨r, e, hre⟩ : ∃ r e : Division E.numProjects, e ≠ r := by
    obtain ⟨z, hz, -⟩ := exists_notMem_line hm (unitDivision ⟨0, hV.numProjects_pos⟩)
      (unitDivision ⟨0, hV.numProjects_pos⟩)
    exact ⟨_, z, hz⟩
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨D, hD⟩
    · have h1 : E.block ∅ e r = fun _ => r := by
        ext k : 1
        simp [block]
      have h2 := hS e r
      rw [h1, hU r] at h2
      exact absurd h2.symm hre
    rcases hA.block_dictatorship hV hE hU hm {D} with h1 | h1
    · exact ⟨D, h1⟩
    rcases hA.block_dictatorship hV hE hU hm (S.erase D) with h2 | h2
    · exact ih _ (Finset.erase_ssubset hD) h2
    -- Neither `D` nor the rest of `S` dictates. Fix the report `r` of the voters outside `S`.
    exfalso
    let g : Division E.numProjects → Division E.numProjects → E.Profile :=
      fun p q i => if i = D then p else if i ∈ S then q else r
    have hg : E.TwoReports fun p q => A (g p q) := by
      refine hA.strategyProof.twoReports g (fun i => ?_) fun p q =>
        hA.mem_segment hV hE ⟨D, hD⟩ (fun i hi => ?_) fun z => ?_
      · by_cases hi : i = D
        · exact Or.inl fun p q => by simp [g, hi]
        · by_cases hiS : i ∈ S
          · exact Or.inr (Or.inl fun p q => by simp [g, hi, hiS])
          · exact Or.inr (Or.inr ⟨r, fun p q => by simp [g, hi, hiS]⟩)
      · by_cases hiD : i = D
        · exact Or.inl (by simp [g, hiD])
        · exact Or.inr (by simp [g, hiD, hi])
      · have h : E.jointReport (g p q) S (fun _ => z) = E.block S z r := by
          ext k : 1
          by_cases hk : k ∈ S
          · simp [jointReport, block, hk]
          · have hkD : k ≠ D := fun h => hk (h ▸ hD)
            simp [jointReport, block, g, hk, hkD]
        rw [h, hS]
    have hg1 : g e r = E.block {D} e r := by
      ext k : 1
      by_cases hk : k = D <;> simp [g, block, hk]
    have hg2 : g r e = E.block (S.erase D) e r := by
      ext k : 1
      by_cases hk : k = D <;> simp [g, block, hk]
    rcases hg.dictatorship hV hm with h | h
    · have h3 : A (g e r) = e := h e r
      rw [hg1, h1] at h3
      exact hre h3.symm
    · have h3 : A (g r e) = e := h r e
      rw [hg2, h2] at h3
      exact hre h3.symm

/-- [BXL27], Proposition 1, "only if": for a strictly convex norm and `m ≥ 3`, a unanimous and
weakly group strategy-proof mechanism is a dictatorship. -/
theorem WeaklyGroupStrategyProof.dictatorship (hA : E.WeaklyGroupStrategyProof A) (hV : E.Valid)
    (hE : E.StrictlyConvex) (hU : E.Unanimous A) (hm : 3 ≤ E.numProjects) :
    E.Dictatorship A := by
  obtain ⟨D, hD⟩ := hA.exists_voter hV hE hU hm Finset.univ fun p q => by
    have h : E.block Finset.univ p q = fun _ => p := by
      ext k : 1
      simp [block]
    rw [h, hU p]
  refine ⟨D, fun P => ?_⟩
  -- If all others report the outcome `A P`, the outcome stays, and it is the report of `D`.
  have h := hA.strategyProof.le_of_agree (P := E.block {D} (P D) (A P)) (P' := P) (p := A P)
    fun i => by
      by_cases hi : i = D
      · exact Or.inl (by simp [block, hi])
      · exact Or.inr (by simp [block, hi])
  rw [hD, disutility_self] at h
  exact hV.eq_of_disutility_eq_zero (h.antisymm (disutility_nonneg _ _))

end Environment

end LoopGT.BudgetAggregation
