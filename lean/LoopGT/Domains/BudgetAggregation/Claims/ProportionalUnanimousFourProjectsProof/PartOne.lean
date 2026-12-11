module

public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects
public import LoopGT.Domains.BudgetAggregation.Claims.ProportionalUnanimousL2Refutation.Proof

/-!
# Solution `proportional_unanimous_four_projects_proof`: part 1

For the `ℓ_2` norm, three projects and an even number `n = 2 k ≥ 2` of voters, no mechanism is
strategy-proof, unanimous and proportional. The case `n = 2` is the sealed solution
`proportional_unanimous_l2_refutation`: no rule of two reports is strategy-proof and unanimous and
selects the mean of two unit divisions (`ProportionalUnanimousL2Refutation.rule_false`).

From a mechanism `A` for `2 k` voters, let `F p q` be `A` at the profile in which the first `k`
voters report `p` and the last `k` report `q`.

* `F` is strategy-proof for each of the two reports: changing the report of a block from `p` to `r`
  one voter at a time, each step makes the outcome no nearer to `p`, by strategy-proofness of `A`
  for the voter who changes.
* `F` is unanimous, since `A` is.
* `F` selects the mean of two unit divisions, since `A` is proportional and each block is half of
  the voters.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.ProportionalUnanimousFourProjectsProof

open LoopGT.BudgetAggregation

/-- The profile of `k + k` voters in which the first `k` report `p` and the others `q`. -/
def blocks {k : ℕ} (p q : Division 3) : Fin (k + k) → Division 3 :=
  fun i => if (i : ℕ) < k then p else q

/-- The first `j` voters report `r`, the other voters of the first block `p`, the second block
`q`. -/
def leftStep {k : ℕ} (p q r : Division 3) (j : ℕ) : Fin (k + k) → Division 3 :=
  fun i => if (i : ℕ) < j then r else if (i : ℕ) < k then p else q

/-- The first block reports `p`, the first `j` voters of the second block `r` and the others
`q`. -/
def rightStep {k : ℕ} (p q r : Division 3) (j : ℕ) : Fin (k + k) → Division 3 :=
  fun i => if (i : ℕ) < k then p else if (i : ℕ) < k + j then r else q

section Chain

variable {k : ℕ} {A : (Fin (k + k) → Division 3) → Division 3}
  (hSP : ∀ (P : Fin (k + k) → Division 3) (i : Fin (k + k)) (r : Division 3),
    ProportionalUnanimousL2Refutation.sqd (P i) (A P) ≤
      ProportionalUnanimousL2Refutation.sqd (P i) (A (Function.update P i r)))
include hSP

theorem left_chain (p q r : Division 3) :
    ∀ j, j ≤ k → ProportionalUnanimousL2Refutation.sqd p (A (leftStep p q r 0)) ≤
      ProportionalUnanimousL2Refutation.sqd p (A (leftStep p q r j)) := by
  intro j
  induction j with
  | zero => exact fun _ => le_refl _
  | succ j ih =>
    intro hj
    have hjk : j < k + k := by omega
    have e1 : leftStep p q r j ⟨j, hjk⟩ = p := by
      simp only [leftStep]
      split_ifs <;> first | rfl | omega
    have e2 : Function.update (leftStep p q r j) ⟨j, hjk⟩ r = leftStep p q r (j + 1) := by
      funext i
      by_cases hi : i = ⟨j, hjk⟩
      · subst hi
        simp [leftStep]
      · rw [Function.update_of_ne hi]
        have hi' : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
        simp only [leftStep]
        split_ifs <;> first | rfl | omega
    have h := hSP (leftStep p q r j) ⟨j, hjk⟩ r
    rw [e1, e2] at h
    exact (ih (by omega)).trans h

theorem right_chain (p q r : Division 3) :
    ∀ j, j ≤ k → ProportionalUnanimousL2Refutation.sqd q (A (rightStep p q r 0)) ≤
      ProportionalUnanimousL2Refutation.sqd q (A (rightStep p q r j)) := by
  intro j
  induction j with
  | zero => exact fun _ => le_refl _
  | succ j ih =>
    intro hj
    have hjk : k + j < k + k := by omega
    have e1 : rightStep p q r j ⟨k + j, hjk⟩ = q := by
      simp only [rightStep]
      split_ifs <;> first | rfl | omega
    have e2 : Function.update (rightStep p q r j) ⟨k + j, hjk⟩ r = rightStep p q r (j + 1) := by
      funext i
      by_cases hi : i = ⟨k + j, hjk⟩
      · subst hi
        simp only [Function.update_self, rightStep]
        split_ifs <;> first | rfl | omega
      · rw [Function.update_of_ne hi]
        have hi' : (i : ℕ) ≠ k + j := fun h => hi (Fin.ext h)
        simp only [rightStep]
        split_ifs <;> first | rfl | omega
    have h := hSP (rightStep p q r j) ⟨k + j, hjk⟩ r
    rw [e1, e2] at h
    exact (ih (by omega)).trans h

end Chain

/-- With the `ℓ_2` norm on three projects, comparing disutilities is comparing squared distances. -/
theorem norm_le_iff (N : Seminorm ℝ (diffSpace 3))
    (hL : ∀ v : diffSpace 3, N v = (∑ j, |v.1 j| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))
    (p q p' q' : Division 3) :
    N (p.diff q) ≤ N (p'.diff q') ↔
      ProportionalUnanimousL2Refutation.sqd p q ≤ ProportionalUnanimousL2Refutation.sqd p' q' := by
  have key : ∀ p q : Division 3,
      N (p.diff q) = Real.sqrt (ProportionalUnanimousL2Refutation.sqd p q) := by
    intro p q
    rw [hL, Real.sqrt_eq_rpow, Fin.sum_univ_three]
    simp only [Real.rpow_two, sq_abs]
    rfl
  rw [key, key, Real.sqrt_le_sqrt_iff (ProportionalUnanimousL2Refutation.sqd_nonneg _ _)]

/-- Part 1 of the conjecture, for every environment of `partOneClass`. -/
theorem partOne_holds :
    LoopGT.Holds family Challenges.ProportionalUnanimousFourProjects.partOneClass
      (fun E => ∀ A : E.Mechanism,
        ¬ Challenges.ProportionalUnanimousFourProjects.IsProportionalRule E A) := by
  rintro ⟨n, m, N⟩ - ⟨hL, hm, hev, h2⟩ A ⟨hSP, hU, hP⟩
  change m = 3 at hm
  subst hm
  change Even n at hev
  change 2 ≤ n at h2
  obtain ⟨k, rfl⟩ := hev
  have hk : 0 < k := by omega
  have hSP' : ∀ (P : Fin (k + k) → Division 3) (i : Fin (k + k)) (r : Division 3),
      ProportionalUnanimousL2Refutation.sqd (P i) (A P) ≤
        ProportionalUnanimousL2Refutation.sqd (P i) (A (Function.update P i r)) :=
    fun P i r => (norm_le_iff N hL _ _ _ _).mp (hSP P i r)
  have l0 : ∀ p q r : Division 3, leftStep (k := k) p q r 0 = blocks p q := by
    intro p q r
    funext i
    simp [leftStep, blocks]
  have lk : ∀ p q r : Division 3, leftStep (k := k) p q r k = blocks r q := by
    intro p q r
    funext i
    simp only [leftStep, blocks]
    split_ifs <;> rfl
  have r0 : ∀ p q r : Division 3, rightStep (k := k) p q r 0 = blocks p q := by
    intro p q r
    funext i
    simp only [rightStep, blocks, add_zero]
    split_ifs <;> rfl
  have rk : ∀ p q r : Division 3, rightStep (k := k) p q r k = blocks p r := by
    intro p q r
    funext i
    simp only [rightStep, blocks]
    have := i.2
    split_ifs <;> rfl
  refine ProportionalUnanimousL2Refutation.rule_false
    (F := fun p q => A (blocks p q)) ⟨?_, ?_, ?_⟩ ?_
  · intro p q r
    have h := left_chain hSP' p q r k le_rfl
    rwa [l0, lk] at h
  · intro p q r
    have h := right_chain hSP' p q r k le_rfl
    rwa [r0, rk] at h
  · intro p
    have e : (blocks (k := k) p p) = fun _ => p := by
      funext i
      simp [blocks]
    change A (blocks p p) = p
    rw [e]
    exact hU p
  · intro i j l
    have h := hP (blocks (unitDivision i) (unitDivision j)) (fun v => by
      change Fin (k + k) at v
      simp only [blocks]
      split_ifs
      · exact ⟨i, rfl⟩
      · exact ⟨j, rfl⟩) l
    refine h.trans ?_
    change 1 / ((k + k : ℕ) : ℝ) * ∑ v : Fin (k + k),
      (blocks (k := k) (unitDivision i) (unitDivision j) v).share l = _
    rw [Fin.sum_univ_add]
    simp only [blocks, Fin.val_castAdd, Fin.is_lt, ite_true, Fin.val_natAdd,
      add_lt_iff_neg_left, not_lt_zero, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
    ring

end LoopGT.BudgetAggregation.ProportionalUnanimousFourProjectsProof
