module

public import LoopGT.Domains.BudgetAggregation.Lemmas.Mechanisms

/-!
# Domain `budget_aggregation`: mechanisms on two reports

The segment lemma ([BXL27], Lemma 3), for a coalition whose members make two reports between them,
and the dictatorship lemma for functions of two reports ([BXL27], Lemmas 4 and 5).
-/

@[expose] public section

namespace LoopGT.BudgetAggregation

namespace Environment

variable {E : Environment} {A : E.Mechanism}

/-! ## The segment lemma -/

/-- For a strictly convex norm, a division off the segment `[p, q]` is worse than some division,
both from `p` and from `q`. -/
theorem StrictlyConvex.exists_better (hE : E.StrictlyConvex) (hV : E.Valid)
    {p q x : Division E.numProjects} (hx : x.share ∉ segment ℝ p.share q.share) :
    ∃ z, E.disutility p z < E.disutility p x ∧ E.disutility q z < E.disutility q x := by
  have hpx : p ≠ x := by
    rintro rfl
    exact hx (left_mem_segment ℝ _ _)
  have hqx : q ≠ x := by
    rintro rfl
    exact hx (right_mem_segment ℝ _ _)
  have ha := hV.disutility_pos hpx
  have hb := hV.disutility_pos hqx
  have hL : E.disutility p q < E.disutility p x + E.disutility q x := by
    refine lt_of_le_of_ne ?_ fun h => hx (hE.mem_segment hV ?_)
    · rw [disutility_comm q x]
      exact disutility_triangle p x q
    · rw [disutility_comm x q]
      exact h.symm
  set a := E.disutility p x
  set b := E.disutility q x
  have h0 : 0 ≤ a / (a + b) := by positivity
  have h1 : a / (a + b) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  refine ⟨p.mix q (a / (a + b)) h0 h1, ?_, ?_⟩
  · rw [disutility_mix_left, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left hL ha
  · rw [disutility_mix_right, disutility_comm q p,
      show 1 - a / (a + b) = b / (a + b) by field_simp; ring, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left hL hb

/-- The segment lemma: if the members of a coalition report `p` or `q`, and the coalition obtains
every division by reporting it jointly, the outcome is on the segment `[p, q]`. -/
theorem WeaklyGroupStrategyProof.mem_segment (hA : E.WeaklyGroupStrategyProof A) (hV : E.Valid)
    (hE : E.StrictlyConvex) {P : E.Profile} {S : Finset (Fin E.numVoters)} (hS : S.Nonempty)
    {p q : Division E.numProjects} (hP : ∀ k ∈ S, P k = p ∨ P k = q)
    (hz : ∀ z, A (E.jointReport P S fun _ => z) = z) :
    (A P).share ∈ segment ℝ p.share q.share := by
  by_contra hx
  obtain ⟨z, hp, hq⟩ := hE.exists_better hV hx
  obtain ⟨k, hk, h⟩ := hA P S (fun _ => z) hS
  rw [hz z] at h
  rcases hP k hk with hk' | hk' <;> rw [hk'] at h
  · exact absurd h (not_le.mpr hp)
  · exact absurd h (not_le.mpr hq)

theorem jointReport_univ (P R : E.Profile) : E.jointReport P Finset.univ R = R := by
  ext k : 1
  simp [jointReport]

/-- [BXL27], Lemma 3: with two voters the outcome is on the segment between the reports. -/
theorem WeaklyGroupStrategyProof.mem_segment_of_two (hA : E.WeaklyGroupStrategyProof A)
    (hV : E.Valid) (hE : E.StrictlyConvex) (hU : E.Unanimous A) (hn : E.numVoters = 2)
    {P : E.Profile} {i j : Fin E.numVoters} (hij : i ≠ j) :
    (A P).share ∈ segment ℝ (P i).share (P j).share := by
  refine hA.mem_segment hV hE (S := Finset.univ) ⟨i, Finset.mem_univ i⟩ (fun k _ => ?_) fun z => ?_
  · have hk : k = i ∨ k = j := by
      rw [Ne, Fin.ext_iff] at hij
      rw [Fin.ext_iff, Fin.ext_iff]
      omega
    rcases hk with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [jointReport_univ]
    exact hU z

end Environment

end LoopGT.BudgetAggregation
