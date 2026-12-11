module

public import LoopGT.Domains.BudgetAggregation.Statements
public import LoopGT.Domains.BudgetAggregation.Lemmas.Geometry
public import LoopGT.Domains.BudgetAggregation.Lemmas.Lp
public import LoopGT.Domains.BudgetAggregation.Lemmas.Mechanisms
public import LoopGT.Domains.BudgetAggregation.Lemmas.TwoVoters
public import LoopGT.Domains.BudgetAggregation.Lemmas.Dictatorship
public import LoopGT.Domains.BudgetAggregation.Lemmas.Fairness

/-!
# Domain `budget_aggregation`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`, which also gives the
source [BXL27] cited here.
Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation

open Environment

/-- The environment with `n` voters, `m` projects and the norm `max_j |v_j|`. -/
noncomputable def supEnvironment (n m : ℕ) : Environment where
  numVoters := n
  numProjects := m
  norm := normSeminorm ℝ (diffSpace m)

theorem supEnvironment_valid {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : (supEnvironment n m).Valid :=
  ⟨hn, hm, fun v h => norm_eq_zero.mp (show ‖v‖ = 0 from h)⟩

theorem familyNonempty : Stmt_nonempty :=
  ⟨supEnvironment 1 1, supEnvironment_valid one_pos one_pos, trivial⟩

theorem memDiffSpaceIff : Stmt_memDiffSpaceIff :=
  ⟨familyNonempty, fun _ hE _ _ =>
    ⟨sum_eq_zero_of_mem_diffSpace, mem_diffSpace_of_sum_eq_zero hE.numProjects_pos⟩⟩

/-- With one project the differences of divisions are all `0`. -/
theorem eq_zero_of_one_project (x : diffSpace 1) : x = 0 := by
  ext j
  have h := sum_eq_zero_of_mem_diffSpace x.2
  rw [Fin.sum_univ_one] at h
  rw [Subsingleton.elim j 0, h]
  rfl

/-- With one project every norm is strictly convex, as no vector of its domain is a unit
vector. -/
theorem supEnvironment_one_strictlyConvex (n : ℕ) : (supEnvironment n 1).StrictlyConvex := by
  intro x _ hx
  have h0 : x = 0 := eq_zero_of_one_project x
  rw [h0, map_zero] at hx
  exact absurd hx zero_ne_one

theorem triangleEquality : Stmt_triangleEquality :=
  ⟨⟨supEnvironment 1 1, supEnvironment_valid one_pos one_pos, supEnvironment_one_strictlyConvex 1⟩,
    fun _ hE hc x y z => ⟨disutility_triangle x z y, hc.mem_segment hE,
      disutility_add_of_mem_segment⟩⟩

theorem lpStrictlyConvex : Stmt_lpStrictlyConvex := fun p hp =>
  ⟨⟨lpEnvironment 1 1 p hp.le, lpEnvironment_valid one_pos one_pos hp.le,
    lpEnvironment_isLp 1 1 hp.le⟩, fun _ _ hE => hE.strictlyConvex hp⟩

theorem l1NotStrictlyConvex : Stmt_l1NotStrictlyConvex :=
  ⟨⟨lpEnvironment 1 3 1 le_rfl, lpEnvironment_valid one_pos three_pos le_rfl,
    lpEnvironment_isLp 1 3 le_rfl, le_refl 3⟩, fun _ _ h => h.1.not_strictlyConvex_one h.2⟩

theorem implications : Stmt_implications :=
  ⟨familyNonempty, fun _ hE _ _ => ⟨WeaklyGroupStrategyProof.strategyProof,
    ParetoEfficient.unanimous hE, Proportional.signProportional hE⟩⟩

theorem dictatorshipProperties : Stmt_dictatorshipProperties :=
  ⟨familyNonempty, fun _ hE _ =>
    ⟨⟨fun P => P ⟨0, hE.numVoters_pos⟩, ⟨0, hE.numVoters_pos⟩, fun _ => rfl⟩,
      fun _ hA => ⟨hA.unanimous, hA.weaklyGroupStrategyProof,
        hA.weaklyGroupStrategyProof.strategyProof, hA.paretoEfficient hE⟩⟩⟩

theorem reportOutcome : Stmt_reportOutcome :=
  ⟨familyNonempty, fun _ hE _ _ hA P i => hA.update_outcome hE P i⟩

theorem twoVoterSegment : Stmt_twoVoterSegment := by
  refine ⟨⟨lpEnvironment 2 2 2 one_le_two, lpEnvironment_valid two_pos two_pos one_le_two,
    (lpEnvironment_isLp 2 2 one_le_two).strictlyConvex one_lt_two, le_refl 2, rfl⟩, ?_⟩
  rintro _ hV ⟨hE, _, hn⟩ _ hU hA _ i j hij
  exact hA.mem_segment_of_two hV hE hU hn hij

/-- For every `p > 1` some environment with three projects and two voters has the `ℓ_p` norm. -/
theorem exists_isLp {p : ℝ} (hp : 1 < p) :
    LoopGT.Witness family (fun E => E.IsLp p ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters) :=
  ⟨lpEnvironment 2 3 p hp.le, lpEnvironment_valid two_pos three_pos hp.le,
    lpEnvironment_isLp 2 3 hp.le, le_refl 3, le_refl 2⟩

/-- Some environment with three projects and two voters has a strictly convex norm. -/
theorem exists_strictlyConvex :
    LoopGT.Witness family (fun E => E.StrictlyConvex ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters) := by
  obtain ⟨E, hV, hE, hm, hn⟩ := exists_isLp one_lt_two
  exact ⟨E, hV, hE.strictlyConvex one_lt_two, hm, hn⟩

theorem dictatorshipIff : Stmt_dictatorshipIff :=
  ⟨exists_strictlyConvex, fun _ hV ⟨hE, hm, _⟩ _ =>
    ⟨fun ⟨hU, hA⟩ => hA.dictatorship hV hE hU hm,
      fun hA => ⟨hA.unanimous, hA.weaklyGroupStrategyProof⟩⟩⟩

theorem impossibility : Stmt_impossibility :=
  ⟨exists_strictlyConvex, fun _ hV ⟨hE, hm, hn⟩ ⟨_, hA, hP, hS⟩ =>
    hA.not_signProportional hV hE hP hm hn hS⟩

theorem lpImpossibility : Stmt_lpImpossibility :=
  fun _ hp => ⟨exists_isLp hp, fun _ hV ⟨hE, hm, hn⟩ =>
    ⟨fun ⟨_, hA, hP, hS⟩ => hA.not_signProportional hV (hE.strictlyConvex hp) hP hm hn hS,
      fun ⟨_, hA, hP, hS⟩ => hA.not_signProportional hV (hE.strictlyConvex hp) hP hm hn
        (hS.signProportional hV)⟩⟩

theorem anonymousImpossibility : Stmt_anonymousImpossibility :=
  ⟨exists_strictlyConvex, fun _ hV ⟨hE, hm, hn⟩ ⟨_, hA, hU, hS⟩ =>
    (hA.dictatorship hV hE hU hm).not_anonymous (by omega) hn hS⟩

theorem groupImpossibility : Stmt_groupImpossibility :=
  ⟨exists_strictlyConvex, fun _ hV ⟨hE, hm, hn⟩ =>
    ⟨fun ⟨_, hA, hU, hS⟩ =>
      (hA.dictatorship hV hE hU hm).not_signProportional (by omega) hn hS,
    fun ⟨_, hA, hU, hS⟩ =>
      (hA.dictatorship hV hE hU hm).not_signProportional (by omega) hn (hS.signProportional hV),
    fun ⟨_, hA, hU, hS⟩ =>
      (hA.dictatorship hV hE hU hm).not_singleMindedPositiveShare hV hn hS⟩⟩

theorem positiveShareImpossibility : Stmt_positiveShareImpossibility :=
  ⟨exists_strictlyConvex, fun _ hV ⟨hE, hm, hn⟩ ⟨_, hA, hP, hS⟩ =>
    hA.not_singleMindedPositiveShare hV hE hP hm hn hS⟩

theorem lpPositiveShareImpossibility : Stmt_lpPositiveShareImpossibility :=
  fun _ hp => ⟨exists_isLp hp, fun _ hV ⟨hE, hm, hn⟩ ⟨_, hA, hP, hS⟩ =>
    hA.not_singleMindedPositiveShare hV (hE.strictlyConvex hp) hP hm hn hS⟩

end LoopGT.BudgetAggregation
