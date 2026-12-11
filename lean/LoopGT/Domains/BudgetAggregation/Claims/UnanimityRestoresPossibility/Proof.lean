module

public import LoopGT.Domains.BudgetAggregation.Claims.UnanimityRestoresPossibility.Euclid
public import LoopGT.Domains.BudgetAggregation.Claims.UnanimityRestoresPossibility.Four

/-!
# Claim `unanimity_restores_possibility`: proof

`Rule.lean` has the mechanisms, `Three.lean`, `Four.lean` and `Euclid.lean` the three cases.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation.UnanimityRestoresPossibility

open Environment

theorem holds_three {E : Environment} (hV : E.Valid) (hE : E.numProjects = 3) :
    ∃ A : E.Mechanism, IsFairRule E A := by
  obtain ⟨n, m, N⟩ := E
  obtain rfl : m = 3 := hE
  exact exists_fairRule_three hV

theorem holds_four {E : Environment} (hV : E.Valid) (hE : E.numProjects = 4)
    (hS : ProjectSymmetric E) : ∃ A : E.Mechanism, IsFairRule E A := by
  obtain ⟨n, m, N⟩ := E
  obtain rfl : m = 4 := hE
  exact exists_fairRule_four hV hS

theorem unanimityRestoresPossibility : Stmt_unanimityRestoresPossibility := by
  have h2 : (1 : ℝ) ≤ 2 := by norm_num
  have hlp : ∀ m, 0 < m → ∀ p (hp : (1 : ℝ) ≤ p), (lpEnvironment 2 m p hp).Valid :=
    fun m hm p hp => lpEnvironment_valid (by norm_num) hm hp
  have hisLp : ∀ m p (hp : (1 : ℝ) ≤ p), (lpEnvironment 2 m p hp).IsLp p :=
    fun m p hp => lpEnvironment_isLp 2 m hp
  refine ⟨⟨?_, fun E hV hE => holds_three hV hE, ?_⟩,
    ⟨?_, fun E hV hE => holds_four hV hE.1 hE.2⟩, fun p hp => ⟨?_, fun E hV hE =>
      holds_four hV hE.1 (projectSymmetric_of_isLp hE.2)⟩,
    ?_, fun E hV hE => exists_unanimousRule hV hE, ?_⟩
  · exact ⟨_, hlp 3 (by norm_num) 2 h2, rfl⟩
  · exact ⟨_, hlp 3 (by norm_num) 2 h2, rfl, (hisLp 3 2 h2).strictlyConvex (by norm_num), le_rfl⟩
  · exact ⟨_, hlp 4 (by norm_num) 2 h2, rfl, projectSymmetric_of_isLp (hisLp 4 2 h2)⟩
  · exact ⟨_, hlp 4 (by norm_num) p hp, rfl, hisLp 4 p hp⟩
  · exact ⟨_, hlp 5 (by norm_num) 2 h2, hisLp 5 2 h2⟩
  · exact ⟨_, hlp 5 (by norm_num) 2 h2, hisLp 5 2 h2, le_rfl, le_rfl⟩

end LoopGT.BudgetAggregation.UnanimityRestoresPossibility
