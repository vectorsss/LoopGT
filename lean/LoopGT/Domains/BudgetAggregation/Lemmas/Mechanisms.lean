module

public import LoopGT.Domains.BudgetAggregation.Lemmas.Geometry

/-!
# Domain `budget_aggregation`: properties of mechanisms

The implications between the properties of mechanisms, and the properties of a dictatorship.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation

namespace Environment

variable {E : Environment} {A : E.Mechanism}

/-! ## Implications -/

/-- Strategy-proofness is weak group strategy-proofness for the coalitions of one voter. -/
theorem WeaklyGroupStrategyProof.strategyProof (hA : E.WeaklyGroupStrategyProof A) :
    E.StrategyProof A := by
  intro P i r
  obtain ⟨j, hj, h⟩ := hA P {i} (fun _ => r) (Finset.singleton_nonempty i)
  obtain rfl := Finset.mem_singleton.mp hj
  have hP : E.jointReport P {j} (fun _ => r) = Function.update P j r := by
    ext k : 1
    simp [jointReport, Function.update_apply]
  rwa [hP] at h

theorem ParetoEfficient.unanimous (hE : E.Valid) (hA : E.ParetoEfficient A) : E.Unanimous A := by
  intro p
  by_contra hne
  have hpos := hE.disutility_pos (Ne.symm hne)
  refine hA (fun _ => p) ⟨p, fun _ => ?_, ⟨0, hE.numVoters_pos⟩, ?_⟩
  · rw [disutility_self]
    exact disutility_nonneg _ _
  · rwa [disutility_self]

theorem Proportional.signProportional (hE : E.Valid) (hA : E.Proportional A) :
    E.SignProportional A := by
  intro P hP j hj
  rw [hA P hP j]
  have hn : (0 : ℝ) < E.numVoters := Nat.cast_pos.mpr hE.numVoters_pos
  positivity

/-! ## Dictatorships -/

theorem Dictatorship.unanimous (hA : E.Dictatorship A) : E.Unanimous A := by
  obtain ⟨D, hD⟩ := hA
  exact fun p => hD _

theorem Dictatorship.weaklyGroupStrategyProof (hA : E.Dictatorship A) :
    E.WeaklyGroupStrategyProof A := by
  obtain ⟨D, hD⟩ := hA
  intro P S R hS
  by_cases hDS : D ∈ S
  · refine ⟨D, hDS, ?_⟩
    rw [hD, disutility_self]
    exact disutility_nonneg _ _
  · obtain ⟨i, hi⟩ := hS
    refine ⟨i, hi, le_of_eq ?_⟩
    rw [hD, hD, jointReport, ite_eq_right hDS]

theorem Dictatorship.paretoEfficient (hE : E.Valid) (hA : E.Dictatorship A) :
    E.ParetoEfficient A := by
  obtain ⟨D, hD⟩ := hA
  rintro P ⟨q, hq, i, hi⟩
  have h := hq D
  rw [hD, disutility_self] at h
  have hPq := hE.eq_of_disutility_eq_zero (h.antisymm (disutility_nonneg _ _))
  rw [hD, hPq] at hi
  exact lt_irrefl _ hi

/-! ## Strategy-proofness -/

/-- [BXL27], Lemma 2: a voter who reports the outcome instead does not change it. -/
theorem StrategyProof.update_outcome (hE : E.Valid) (hA : E.StrategyProof A) (P : E.Profile)
    (i : Fin E.numVoters) : A (Function.update P i (A P)) = A P := by
  have h := hA (Function.update P i (A P)) i (P i)
  rw [Function.update_self, Function.update_idem, Function.update_eq_self, disutility_self] at h
  exact (hE.eq_of_disutility_eq_zero (h.antisymm (disutility_nonneg _ _))).symm

end Environment

end LoopGT.BudgetAggregation
