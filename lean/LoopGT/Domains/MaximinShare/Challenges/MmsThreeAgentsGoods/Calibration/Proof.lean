module

public import LoopGT.Domains.MaximinShare.Challenges.MmsThreeAgentsGoods.Calibration

/-!
# Calibration of the challenge `mms_three_agents_goods`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`, which also gives the sources cited here.

The values of the instances are natural numbers, but for `choreItem`. So the lemmas about
`natInstance` reduce every fact about their maximin shares and allocations to natural numbers,
`natValue`, and the finitely many allocations of `nineItems` and `proportionalItems` are checked
by the kernel.
-/

@[expose] public section

noncomputable section

namespace LoopGT.MaximinShare.Challenges.MmsThreeAgentsGoods.Calibration

open LoopGT.MaximinShare

/-! ## The maximin share -/

/-- The maximin share is attained: some partition has three bundles worth at least that much. -/
theorem exists_mms_le (I : Instance 3) (i : Fin 3) :
    ∃ B : I.Partition, ∀ k, I.mms i ≤ I.bundleValue i (I.bundle B k) := by
  obtain ⟨B, hB⟩ := exists_eq_ciSup_of_finite
    (f := fun B : I.Partition => ⨅ k : Fin 3, I.bundleValue i (I.bundle B k))
  refine ⟨B, fun k => ?_⟩
  rw [Instance.mms, ← hB]
  exact ciInf_le (Set.finite_range _).bddBelow k

/-- The maximin share is at least what the least bundle of any partition is worth. -/
theorem le_mms (I : Instance 3) (i : Fin 3) {x : ℝ} (B : I.Partition)
    (hB : ∀ k, x ≤ I.bundleValue i (I.bundle B k)) : x ≤ I.mms i :=
  (le_ciInf hB).trans
    (le_ciSup (f := fun B : I.Partition => ⨅ k : Fin 3, I.bundleValue i (I.bundle B k))
      (Set.finite_range _).bddAbove B)

/-- A set of goods has a nonnegative value. -/
theorem bundleValue_nonneg {I : Instance 3} (hI : I.Valid) (i : Fin 3)
    (S : Finset (Fin I.numItems)) : 0 ≤ I.bundleValue i S :=
  Finset.sum_nonneg fun j _ => hI.value_nonneg i j

/-- The maximin share for goods is nonnegative. -/
theorem mms_nonneg {I : Instance 3} (hI : I.Valid) (i : Fin 3) : 0 ≤ I.mms i :=
  le_mms I i (fun _ => 0) fun _ => bundleValue_nonneg hI i _

/-- For goods, an `r`-MMS allocation is `r'`-MMS for every `r' ≤ r`. -/
theorem hasMMSAllocation_of_le {I : Instance 3} (hI : I.Valid) {r r' : ℝ} (hr : r' ≤ r)
    (h : I.HasMMSAllocation r) : I.HasMMSAllocation r' := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun i => (mul_le_mul_of_nonneg_right hr (mms_nonneg hI i)).trans (hA i)⟩

/-- For goods, every allocation is `r`-MMS for every `r ≤ 0`. -/
theorem hasMMSAllocation_of_nonpos {I : Instance 3} (hI : I.Valid) {r : ℝ} (hr : r ≤ 0) :
    I.HasMMSAllocation r :=
  ⟨fun _ => 0, fun i => (mul_nonpos_of_nonpos_of_nonneg hr (mms_nonneg hI i)).trans
    (bundleValue_nonneg hI i _)⟩

/-! ## Instances whose values are natural numbers -/

/-- The instance with `m` items whose values are the natural numbers `v i j`. -/
def natInstance (m : ℕ) (v : Fin 3 → Fin m → ℕ) : Instance 3 where
  numItems := m
  value i j := v i j

/-- The value to the agent `i` of the bundle `k` of the partition `B`, as a natural number. -/
def natValue {m : ℕ} (v : Fin 3 → Fin m → ℕ) (B : Fin m → Fin 3) (i k : Fin 3) : ℕ :=
  ∑ j, if B j = k then v i j else 0

section natInstance

variable {m : ℕ} {v : Fin 3 → Fin m → ℕ}

theorem natInstance_valid : (natInstance m v).Valid := ⟨fun _ _ => Nat.cast_nonneg _⟩

theorem natInstance_bundleValue (B : Fin m → Fin 3) (i k : Fin 3) :
    (natInstance m v).bundleValue i ((natInstance m v).bundle B k) = (natValue v B i k : ℝ) := by
  rw [natValue, ← Finset.sum_filter, Nat.cast_sum]
  rfl

/-- The values of the three bundles of a partition sum to the value of all the items. -/
theorem natValue_sum (B : Fin m → Fin 3) (i : Fin 3) :
    natValue v B i 0 + natValue v B i 1 + natValue v B i 2 = ∑ j, v i j := by
  simp only [natValue, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize B j = k
  fin_cases k <;> simp

/-- Some bundle of any partition is worth at most a third of all the items, rounded down. -/
theorem exists_natValue_le (B : Fin m → Fin 3) (i : Fin 3) :
    ∃ k, natValue v B i k ≤ (∑ j, v i j) / 3 := by
  have h := natValue_sum (v := v) B i
  by_contra! hlt
  have h0 := hlt 0
  have h1 := hlt 1
  have h2 := hlt 2
  omega

theorem natInstance_le_mms {i : Fin 3} {x : ℕ} (B : Fin m → Fin 3)
    (hB : ∀ k, x ≤ natValue v B i k) : (x : ℝ) ≤ (natInstance m v).mms i := by
  refine le_mms _ i B fun k => ?_
  rw [natInstance_bundleValue]
  exact_mod_cast hB k

theorem natInstance_mms_le {i : Fin 3} {x : ℕ}
    (h : ∀ B : Fin m → Fin 3, ∃ k, natValue v B i k ≤ x) : (natInstance m v).mms i ≤ x := by
  obtain ⟨B, hB⟩ := exists_mms_le (natInstance m v) i
  obtain ⟨k, hk⟩ := h B
  refine (hB k).trans ((natInstance_bundleValue B i k).trans_le ?_)
  exact_mod_cast hk

/-- A partition into three bundles worth a third of all the items, rounded down, is maximin. -/
theorem natInstance_mms_eq {i : Fin 3} {x : ℕ} (hx : (∑ j, v i j) / 3 = x) (B : Fin m → Fin 3)
    (hB : ∀ k, x ≤ natValue v B i k) : (natInstance m v).mms i = x :=
  le_antisymm (natInstance_mms_le fun B' => hx ▸ exists_natValue_le B' i)
    (natInstance_le_mms B hB)

theorem natInstance_hasMMSAllocation {r : ℝ} :
    (natInstance m v).HasMMSAllocation r ↔
      ∃ A : Fin m → Fin 3, ∀ i, r * (natInstance m v).mms i ≤ natValue v A i i := by
  have h (A : Fin m → Fin 3) : (natInstance m v).IsMMSAllocation r A ↔
      ∀ i, r * (natInstance m v).mms i ≤ natValue v A i i :=
    forall_congr' fun i => by rw [natInstance_bundleValue]
  exact exists_congr h

end natInstance

/-! ## The instances `unitItems m` -/

theorem unitItems_eq (m : ℕ) : unitItems m = natInstance m (fun _ _ => 1) := by
  simp [unitItems, natInstance]

theorem unitItems_valid (m : ℕ) : (unitItems m).Valid := ⟨fun _ _ => zero_le_one⟩

theorem unitItems_one_mms (i : Fin 3) : (unitItems 1).mms i = 0 := by
  rw [unitItems_eq, natInstance_mms_eq (x := 0) (by simp) (fun _ => 0) fun _ => Nat.zero_le _,
    Nat.cast_zero]

theorem unitItems_three_mms (i : Fin 3) : (unitItems 3).mms i = 1 := by
  rw [unitItems_eq, natInstance_mms_eq (x := 1) (by simp) ![0, 1, 2] (by revert i; decide),
    Nat.cast_one]

theorem unitItems_four_mms (i : Fin 3) : (unitItems 4).mms i = 1 := by
  rw [unitItems_eq, natInstance_mms_eq (x := 1) (by simp) ![0, 1, 2, 2] (by revert i; decide),
    Nat.cast_one]

/-- One item worth `1` to everyone has an `r`-MMS allocation for every `r`. -/
theorem unitItems_one_hasMMSAllocation (r : ℝ) : (unitItems 1).HasMMSAllocation r :=
  ⟨fun _ => 0, fun i => by
    rw [unitItems_one_mms, mul_zero]
    exact bundleValue_nonneg (unitItems_valid 1) i _⟩

/-- With `m` items worth `1` to everyone, of which one agent receives at most `m / 3`, and maximin
shares `1 = m / 3`, no allocation is `r`-MMS for `r > 1`. -/
theorem unitItems_le_one {m : ℕ} (hm : m / 3 = 1) (hmms : ∀ i, (unitItems m).mms i = 1) {r : ℝ}
    (h : (unitItems m).HasMMSAllocation r) : r ≤ 1 := by
  rw [unitItems_eq] at hmms h
  obtain ⟨A, hA⟩ := natInstance_hasMMSAllocation.1 h
  obtain ⟨k, hk⟩ := exists_natValue_le (v := fun _ _ => 1) A 0
  have hk' : natValue (fun _ _ => 1) A k k ≤ 1 := by simpa [natValue, hm] using hk
  have h := hA k
  rw [hmms, mul_one] at h
  exact h.trans (by exact_mod_cast hk')

theorem unitItems_three_iff (r : ℝ) : (unitItems 3).HasMMSAllocation r ↔ r ≤ 1 := by
  refine ⟨unitItems_le_one rfl unitItems_three_mms, fun hr => ?_⟩
  refine hasMMSAllocation_of_le (unitItems_valid 3) hr ?_
  have hmms := unitItems_three_mms
  rw [unitItems_eq] at hmms ⊢
  refine natInstance_hasMMSAllocation.2 ⟨(![0, 1, 2] : Fin 3 → Fin 3), fun i => ?_⟩
  rw [hmms, one_mul]
  have h : 1 ≤ natValue (fun _ _ => 1) ![0, 1, 2] i i := by revert i; decide
  exact_mod_cast h

theorem unitItems_four_iff (r : ℝ) : (unitItems 4).HasMMSAllocation r ↔ r ≤ 1 := by
  refine ⟨unitItems_le_one rfl unitItems_four_mms, fun hr => ?_⟩
  refine hasMMSAllocation_of_le (unitItems_valid 4) hr ?_
  have hmms := unitItems_four_mms
  rw [unitItems_eq] at hmms ⊢
  refine natInstance_hasMMSAllocation.2 ⟨(![0, 1, 2, 2] : Fin 4 → Fin 3), fun i => ?_⟩
  rw [hmms, one_mul]
  have h : 1 ≤ natValue (fun _ _ => 1) ![0, 1, 2, 2] i i := by revert i; decide
  exact_mod_cast h

/-! ## The instances `nineItems` and `tenItems` -/

/-- The values of `nineItems`, as natural numbers. -/
def nineValue : Fin 3 → Fin 9 → ℕ :=
  ![![1, 16, 23, 26, 4, 10, 12, 19, 9],
    ![1, 16, 22, 26, 4, 9, 13, 20, 9],
    ![1, 15, 23, 25, 4, 10, 13, 20, 9]]

theorem nineItems_eq : nineItems = natInstance 9 nineValue := by
  unfold nineItems natInstance
  congr 1
  funext i j
  fin_cases i <;> fin_cases j <;> simp [nineValue]

/-- A maximin partition of `nineItems` for each agent: the rows of the matrix of [FST21],
Section 2, for R, its columns for C, and `e_2 e_4`, `e_3 e_5 e_7`, `e_1 e_6 e_8 e_9` for U. -/
def ninePartition : Fin 3 → Fin 9 → Fin 3 :=
  ![![0, 0, 0, 1, 1, 1, 2, 2, 2],
    ![0, 1, 2, 0, 1, 2, 0, 1, 2],
    ![2, 0, 1, 0, 1, 2, 1, 2, 2]]

theorem nineItems_valid : nineItems.Valid := nineItems_eq ▸ natInstance_valid

theorem nineItems_mms (i : Fin 3) : nineItems.mms i = 40 := by
  rw [nineItems_eq, natInstance_mms_eq (x := 40) (by revert i; decide +kernel) (ninePartition i)
    (by revert i; decide +kernel)]
  norm_num

/-- In every allocation of `nineItems` some agent receives at most `39`: the check of the `3^9`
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

theorem nine_exists_le (A : Fin 9 → Fin 3) : ∃ i, natValue nineValue A i i ≤ 39 := by
  rcases nine_check (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) (A 6) (A 7) (A 8) with h | h | h
  · exact ⟨0, by simpa [natValue, Fin.sum_univ_succ, nineValue, add_assoc] using h⟩
  · exact ⟨1, by simpa [natValue, Fin.sum_univ_succ, nineValue, add_assoc] using h⟩
  · exact ⟨2, by simpa [natValue, Fin.sum_univ_succ, nineValue, add_assoc] using h⟩

/-- The largest `r` for which `nineItems` has an `r`-MMS allocation is `39/40`. The allocation gives
`e_1 e_2 e_3 e_5` to R, `e_4 e_7` to C and `e_6 e_8 e_9` to U. -/
theorem nineItems_iff (r : ℝ) : nineItems.HasMMSAllocation r ↔ r ≤ 39 / 40 := by
  have hmms := nineItems_mms
  constructor
  · intro h
    rw [nineItems_eq] at hmms h
    obtain ⟨A, hA⟩ := natInstance_hasMMSAllocation.1 h
    obtain ⟨i, hi⟩ := nine_exists_le A
    have h := hA i
    have hi' : (natValue nineValue A i i : ℝ) ≤ 39 := by exact_mod_cast hi
    rw [hmms] at h
    linarith
  · refine fun hr => hasMMSAllocation_of_le nineItems_valid hr ?_
    rw [nineItems_eq] at hmms ⊢
    refine natInstance_hasMMSAllocation.2
      ⟨(![0, 0, 0, 1, 0, 2, 1, 2, 2] : Fin 9 → Fin 3), fun i => ?_⟩
    have h : 39 ≤ natValue nineValue ![0, 0, 0, 1, 0, 2, 1, 2, 2] i i := by
      revert i; decide +kernel
    have h' : (39 : ℝ) ≤ natValue nineValue ![0, 0, 0, 1, 0, 2, 1, 2, 2] i i := by
      exact_mod_cast h
    rw [hmms]
    linarith

theorem nineItems_exceedsGap (δ : ℝ) : exceedsGap nineItems δ ↔ δ < 1 / 40 := by
  rw [exceedsGap, nineItems_iff, not_le]
  constructor <;> intro h <;> linarith

/-- The values of `tenItems`, as natural numbers. -/
def tenValue : Fin 3 → Fin 10 → ℕ :=
  ![![1, 16, 23, 26, 4, 10, 12, 19, 9, 0],
    ![1, 16, 22, 26, 4, 9, 13, 20, 9, 0],
    ![1, 15, 23, 25, 4, 10, 13, 20, 9, 0]]

theorem tenItems_eq : tenItems = natInstance 10 tenValue := by
  unfold tenItems natInstance
  congr 1
  funext i j
  fin_cases i <;> fin_cases j <;> simp [tenValue]

theorem tenItems_valid : tenItems.Valid := tenItems_eq ▸ natInstance_valid

theorem tenItems_mms (i : Fin 3) : tenItems.mms i = 40 := by
  rw [tenItems_eq, natInstance_mms_eq (x := 40) (by revert i; decide +kernel)
    (Fin.snoc (α := fun _ => Fin 3) (ninePartition i) 0) (by revert i; decide +kernel)]
  norm_num

/-- The tenth item is worth `0`, so a bundle of `tenItems` is worth what its items among the first
nine are. -/
theorem ten_natValue (A : Fin 10 → Fin 3) (i k : Fin 3) :
    natValue tenValue A i k = natValue nineValue (fun j => A j.castSucc) i k := by
  have hv : ∀ i j, tenValue i (Fin.castSucc j) = nineValue i j := by decide
  have h0 : ∀ i, tenValue i (Fin.last 9) = 0 := by decide
  rw [natValue, Fin.sum_univ_castSucc]
  simp only [hv, h0, ite_self, add_zero]
  rfl

theorem tenItems_exceedsGap {δ : ℝ} (hδ : δ < 1 / 40) : exceedsGap tenItems δ := by
  have hmms := tenItems_mms
  intro h
  rw [tenItems_eq] at hmms h
  obtain ⟨A, hA⟩ := natInstance_hasMMSAllocation.1 h
  obtain ⟨i, hi⟩ := nine_exists_le fun j => A (Fin.castSucc j)
  have h := hA i
  rw [← ten_natValue] at hi
  have hi' : (natValue tenValue A i i : ℝ) ≤ 39 := by exact_mod_cast hi
  rw [hmms] at h
  linarith

/-! ## The instance `proportionalItems` -/

/-- The values of `proportionalItems`, as natural numbers. -/
def proportionalValue : Fin 3 → Fin 8 → ℕ :=
  ![![18, 18, 30, 3, 3, 12, 12, 12],
    ![22, 20, 25, 3, 5, 11, 11, 11],
    ![22, 22, 31, 0, 0, 11, 11, 11]]

theorem proportionalItems_eq : proportionalItems = natInstance 8 proportionalValue := by
  unfold proportionalItems natInstance
  congr 1
  funext i j
  fin_cases i <;> fin_cases j <;> simp [proportionalValue]

theorem proportionalItems_valid : proportionalItems.Valid :=
  proportionalItems_eq ▸ natInstance_valid

/-- Every partition of `proportionalItems` has a bundle worth at most `33` to the agent U: the check
of the `3^8` partitions, where `a₀, ..., a₇` are the bundles of the items. -/
theorem proportional_check : ∀ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : Fin 3, ∃ k : Fin 3,
    (if a₀ = k then 22 else 0) + (if a₁ = k then 22 else 0) + (if a₂ = k then 31 else 0) +
      (if a₃ = k then 0 else 0) + (if a₄ = k then 0 else 0) + (if a₅ = k then 11 else 0) +
      (if a₆ = k then 11 else 0) + (if a₇ = k then 11 else 0) ≤ 33 := by
  decide +kernel

theorem proportional_exists_le (B : Fin 8 → Fin 3) :
    ∃ k, natValue proportionalValue B 2 k ≤ 33 := by
  obtain ⟨k, hk⟩ := proportional_check (B 0) (B 1) (B 2) (B 3) (B 4) (B 5) (B 6) (B 7)
  exact ⟨k, by simpa [natValue, Fin.sum_univ_succ, proportionalValue, add_assoc] using hk⟩

/-- `proportionalItems` has a `1`-MMS allocation: `e_2 e_5 e_6 e_7` to R, `e_4 e_8` to C and
`e_3 e_9` to U. The maximin shares of R and C are at most their proportional shares `36`, and that
of U is at most `33`. -/
theorem proportionalItems_hasMMSAllocation : proportionalItems.HasMMSAllocation 1 := by
  rw [proportionalItems_eq]
  refine natInstance_hasMMSAllocation.2
    ⟨(![0, 2, 1, 0, 0, 0, 1, 2] : Fin 8 → Fin 3), fun i => ?_⟩
  have hmms : (natInstance 8 proportionalValue).mms i ≤ ((![36, 36, 33] i : ℕ) : ℝ) := by
    refine natInstance_mms_le fun B => ?_
    by_cases hi : i = 2
    · subst hi
      exact proportional_exists_le B
    · obtain ⟨k, hk⟩ := exists_natValue_le (v := proportionalValue) B i
      refine ⟨k, hk.trans ?_⟩
      clear hk
      revert i
      decide +kernel
  have h : ![36, 36, 33] i ≤ natValue proportionalValue ![0, 2, 1, 0, 0, 0, 1, 2] i i := by
    clear hmms
    revert i
    decide +kernel
  rw [one_mul]
  exact hmms.trans (by exact_mod_cast h)

/-! ## The instance `choreItem` -/

theorem choreItem_not_valid : ¬ choreItem.Valid := fun h => by
  have := h.value_nonneg 0 0
  norm_num at this

/-- Every bundle of `choreItem` is worth at least `-1`, and the one that holds the chore is worth
`-1`. -/
theorem choreItem_bundleValue (B : Fin 1 → Fin 3) (i k : Fin 3) :
    choreItem.bundleValue i (choreItem.bundle B k) = if B 0 = k then -1 else 0 := by
  change ∑ j ∈ Finset.univ.filter (fun j : Fin 1 => B j = k), (-1 : ℝ) = _
  rw [Finset.sum_filter, Fin.sum_univ_one]

theorem choreItem_mms (i : Fin 3) : choreItem.mms i = -1 := by
  refine le_antisymm ?_ (le_mms _ i (fun _ => 0) fun k => ?_)
  · obtain ⟨B, hB⟩ := exists_mms_le choreItem i
    have h := (hB (B 0)).trans_eq (choreItem_bundleValue B i (B 0))
    simpa using h
  · refine le_of_le_of_eq ?_ (choreItem_bundleValue (fun _ => 0) i k).symm
    split_ifs <;> norm_num

/-- The agent who receives the chore receives `-1`, less than `(1 - δ) * (-1)`. -/
theorem choreItem_exceedsGap {δ : ℝ} (hδ : 0 < δ) : exceedsGap choreItem δ := by
  rintro ⟨A, hA⟩
  have h := (hA (A 0)).trans_eq (choreItem_bundleValue A (A 0) (A 0))
  rw [choreItem_mms, ite_eq_left rfl] at h
  linarith

/-! ## The two sides of the challenge -/

theorem family_nonempty : LoopGT.Witness family (fun _ => True) :=
  ⟨unitItems 0, unitItems_valid 0, trivial⟩

/-- For goods, a gap above `δ` is a gap above every `δ' ≤ δ`. -/
theorem exceedsGap_of_le {I : Instance 3} (hI : I.Valid) {δ δ' : ℝ} (hδ : δ' ≤ δ)
    (h : exceedsGap I δ) : exceedsGap I δ' :=
  fun h' => h (hasMMSAllocation_of_le hI (by linarith) h')

theorem upper_iff (c : ℚ) : upper c ↔
    (c < 1 / 12 ∧ ∀ I : Instance 3, I.Valid → I.HasMMSAllocation (1 - (c : ℝ))) := by
  have hc : (c : ℝ) < upperBaseline ↔ c < 1 / 12 := by
    rw [upperBaseline, show (1 / 12 : ℝ) = ((1 / 12 : ℚ) : ℝ) by norm_num, Rat.cast_lt]
  constructor
  · rintro ⟨_, h, hI⟩
    exact ⟨hc.1 h, fun I hv => not_not.1 (hI I hv trivial)⟩
  · rintro ⟨h, hI⟩
    exact ⟨family_nonempty, hc.2 h, fun I hv _ => not_not.2 (hI I hv)⟩

theorem lower_iff (c : ℚ) : lower c ↔
    (1 / 40 < c ∧
      ∀ r : ℝ, 1 - (c : ℝ) < r → ∃ I : Instance 3, I.Valid ∧ ¬ I.HasMMSAllocation r) := by
  have hc : lowerBaseline < (c : ℝ) ↔ 1 / 40 < c := by
    rw [lowerBaseline, show (1 / 40 : ℝ) = ((1 / 40 : ℚ) : ℝ) by norm_num, Rat.cast_lt]
  constructor
  · rintro ⟨h, hI⟩
    refine ⟨hc.1 h, fun r hr => ?_⟩
    obtain ⟨I, hv, _, hgap⟩ := hI (1 - r) (by linarith)
    refine ⟨I, hv, fun h' => hgap ?_⟩
    rwa [sub_sub_cancel]
  · rintro ⟨h, hI⟩
    refine ⟨hc.2 h, fun b hb => ?_⟩
    obtain ⟨I, hv, hgap⟩ := hI (1 - b) (by linarith)
    exact ⟨I, hv, trivial, hgap⟩

/-- No value below `1/40` is an upper bound on the gap: `nineItems` exceeds it. -/
theorem not_upper {c : ℚ} (hc : c < 1 / 40) : ¬ upper c := by
  intro h
  have h' := (nineItems_iff _).1 (((upper_iff c).1 h).2 nineItems nineItems_valid)
  have hc' : (c : ℝ) < ((1 / 40 : ℚ) : ℝ) := Rat.cast_lt.2 hc
  norm_num at hc'
  linarith

/-- No instance has a gap above `1`: every allocation is `0`-MMS. -/
theorem not_lower {c : ℚ} (hc : 1 < c) : ¬ lower c := by
  intro h
  have hc' : ((1 : ℚ) : ℝ) < (c : ℝ) := Rat.cast_lt.2 hc
  norm_num at hc'
  obtain ⟨I, hI, hgap⟩ := ((lower_iff c).1 h).2 0 (by linarith)
  exact hgap (hasMMSAllocation_of_nonpos hI le_rfl)

/-! ## The targets -/

theorem lowerMonotone : Stmt_lowerMonotone :=
  ⟨family_nonempty, fun _ hI _ _ _ hδ h => exceedsGap_of_le hI hδ h⟩

theorem upperMonotone : Stmt_upperMonotone :=
  ⟨family_nonempty, fun _ hI _ _ _ hδ h h' => h (exceedsGap_of_le hI hδ h')⟩

theorem upperFloor : Stmt_upperFloor := fun _ hc => not_upper hc

theorem lowerBaselineHolds : Stmt_lowerBaselineHolds :=
  ⟨rfl, fun b hb => ⟨nineItems, nineItems_valid, trivial, (nineItems_exceedsGap b).2 hb⟩⟩

theorem knownNineItems : Stmt_knownNineItems :=
  ⟨nineItems_valid, nineItems_mms, nineItems_exceedsGap⟩

theorem gapSides : Stmt_gapSides :=
  ⟨not_upper (by norm_num), not_lower (by norm_num), upper_iff⟩

theorem inLimit : Stmt_inLimit :=
  ⟨lower_iff, fun δ hδ => (nineItems_exceedsGap δ).2 hδ,
    fun h => lt_irrefl _ ((nineItems_exceedsGap _).1 h)⟩

theorem everyInstance : Stmt_everyInstance := by
  refine ⟨not_upper (by norm_num), ⟨unitItems_valid 1, unitItems_one_hasMMSAllocation⟩,
    fun c hc => ?_⟩
  rw [lower_iff]
  simp only [hc, true_and]
  push Not
  rfl

theorem anyNumberOfItems : Stmt_anyNumberOfItems := by
  refine ⟨fun c => ?_, tenItems_valid, fun _ => tenItems_exceedsGap⟩
  rw [upper_iff]
  refine and_congr_right fun _ => ⟨fun h m v hv => h _ ⟨hv⟩, fun h I hI => ?_⟩
  exact h I.numItems I.value hI.value_nonneg

theorem goodsThreeAgents : Stmt_goodsThreeAgents :=
  ⟨choreItem_not_valid, fun _ => choreItem_exceedsGap, fun _ => not_lower⟩

theorem zeroShare : Stmt_zeroShare := by
  refine ⟨unitItems_valid 1, unitItems_one_mms,
    fun δ => not_not.2 (unitItems_one_hasMMSAllocation (1 - δ)), not_not.2 ?_⟩
  rw [unitItems_three_iff, sub_zero]

theorem maximinShare : Stmt_maximinShare := by
  refine ⟨fun δ => ?_, ?_, proportionalItems_valid, not_not.2 ?_⟩
  · rw [exceedsGap, unitItems_four_iff, not_le]
    constructor <;> intro h <;> linarith
  · rw [exceedsGap, unitItems_three_iff]
    norm_num
  · rw [sub_zero]
    exact proportionalItems_hasMMSAllocation

theorem oneAllocation : Stmt_oneAllocation :=
  ⟨unitItems_three_iff, not_upper (by norm_num)⟩

end LoopGT.MaximinShare.Challenges.MmsThreeAgentsGoods.Calibration
