module

public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects
public import LoopGT.Domains.BudgetAggregation.Claims.ProportionalUnanimousFourProjectsProof.Median
public import LoopGT.Domains.BudgetAggregation.Claims.ProportionalUnanimousFourProjectsProof.Cube

/-!
# Solution `proportional_unanimous_four_projects_proof`: part 2

For four projects, a norm that does not change under the permutations of the projects and `n ≥ 1`
voters, the *cube median* is strategy-proof, unanimous, anonymous and proportional. In each cube
coordinate (`Cube.lean`) it selects the median of the `n` reports and the `n + 1` phantoms
`-1 + 2 k / n` (`Median.lean`).

* It selects a division (`feasible`). The division `q` has `4 q_j = 1 + s_j · (a, b, c)` for a sign
  vector `s_j`. If `1 + s · M < 0` at the medians `M`, then fewer than `n` voters have a report
  above the median in some coordinate, in the direction of `s`, since in each coordinate at most
  `n (s_k M_k + 1) / 2` do. So some voter has none, and her report `p` has
  `1 + s · (a, b, c)(p) ≤ 1 + s · M < 0`, which no division has.
* It is strategy-proof: a voter moves no median closer to her own coordinate by another report, and
  the norm is monotone in the absolute values of the cube coordinates.
* It is unanimous, since the median of `n` values `t ∈ [-1, 1]` and the phantoms is `t`, and
  anonymous, since a median does not depend on the order of its values.
* It is proportional: at a single-minded profile every cube coordinate of every report is `1` or
  `-1`, so every median is the mean, and the division is the mean of the reports.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.ProportionalUnanimousFourProjectsProof

open LoopGT.BudgetAggregation Finset

/-! ## The cube coordinates of a division -/

/-- The share of every project in terms of the cube coordinates. -/
theorem share_eq (q : Division 4) (j : Fin 4) :
    q.share j = 1 / 4 + cube (cx q.share) (cy q.share) (cz q.share) j := by
  have hs := q.sum_share
  rw [Fin.sum_univ_four] at hs
  fin_cases j <;> simp [cube, cx, cy, cz] <;> linarith

theorem cx_mem (q : Division 4) : -1 ≤ cx q.share ∧ cx q.share ≤ 1 := by
  have hs := q.sum_share
  rw [Fin.sum_univ_four] at hs
  have := q.share_nonneg
  have h0 := this 0
  have h1 := this 1
  have h2 := this 2
  have h3 := this 3
  constructor <;> simp only [cx] <;> linarith

theorem cy_mem (q : Division 4) : -1 ≤ cy q.share ∧ cy q.share ≤ 1 := by
  have hs := q.sum_share
  rw [Fin.sum_univ_four] at hs
  have := q.share_nonneg
  have h0 := this 0
  have h1 := this 1
  have h2 := this 2
  have h3 := this 3
  constructor <;> simp only [cy] <;> linarith

theorem cz_mem (q : Division 4) : -1 ≤ cz q.share ∧ cz q.share ≤ 1 := by
  have hs := q.sum_share
  rw [Fin.sum_univ_four] at hs
  have := q.share_nonneg
  have h0 := this 0
  have h1 := this 1
  have h2 := this 2
  have h3 := this 3
  constructor <;> simp only [cz] <;> linarith

/-- The sign vector of the project `j`: `4 q_j = 1 + s_j · (a, b, c)`. -/
def sgn (j : Fin 4) (k : Fin 3) : ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] j k

theorem sgn_cases (j : Fin 4) (k : Fin 3) : sgn j k = 1 ∨ sgn j k = -1 := by
  fin_cases j <;> fin_cases k <;> simp [sgn]

theorem cube_eq_sgn (a b c : ℝ) (j : Fin 4) :
    1 / 4 + cube a b c j = (1 + sgn j 0 * a + sgn j 1 * b + sgn j 2 * c) / 4 := by
  fin_cases j <;> simp [cube, sgn] <;> ring

/-! ## Feasibility -/

variable {n : ℕ}

theorem signed_count {x : Fin n → ℝ} {M : ℝ} (h : Good x M) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ((univ.filter fun i => s * M < s * x i).card : ℝ) ≤ n * (s * M + 1) / 2 := by
  rcases hs with rfl | rfl
  · simpa using h.1
  · have e : (univ.filter fun i => -1 * M < -1 * x i) = univ.filter fun i => x i < M := by
      ext i
      simp
    rw [e]
    have := h.2
    linarith

/-- If every value satisfies a constraint `1 + s · (x, y, z) ≥ 0` with signs `s`, so do the
medians. -/
theorem feasible_signs (hn : 0 < n) {x y z : Fin n → ℝ} {s₁ s₂ s₃ : ℝ}
    (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1) (h₃ : s₃ = 1 ∨ s₃ = -1)
    (hall : ∀ i, 0 ≤ 1 + s₁ * x i + s₂ * y i + s₃ * z i) :
    0 ≤ 1 + s₁ * pmed x + s₂ * pmed y + s₃ * pmed z := by
  by_contra hlt
  rw [not_le] at hlt
  have c₁ := signed_count (good_pmed hn x) h₁
  have c₂ := signed_count (good_pmed hn y) h₂
  have c₃ := signed_count (good_pmed hn z) h₃
  set A₁ := univ.filter fun i => s₁ * pmed x < s₁ * x i
  set A₂ := univ.filter fun i => s₂ * pmed y < s₂ * y i
  set A₃ := univ.filter fun i => s₃ * pmed z < s₃ * z i
  have hcov : (univ : Finset (Fin n)) ⊆ A₁ ∪ A₂ ∪ A₃ := by
    intro i _
    by_contra hi
    simp only [A₁, A₂, A₃, mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hi
    have := hall i
    linarith [hi.1.1, hi.1.2, hi.2]
  have hc := (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_univ, Fintype.card_fin] at hc
  have hc' : (n : ℝ) ≤ A₁.card + A₂.card + A₃.card := by exact_mod_cast hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

/-! ## The mechanism -/

/-- The median of the first cube coordinates of the reports. -/
def medX (P : Fin n → Division 4) : ℝ := pmed fun i => cx (P i).share

/-- The median of the second cube coordinates of the reports. -/
def medY (P : Fin n → Division 4) : ℝ := pmed fun i => cy (P i).share

/-- The median of the third cube coordinates of the reports. -/
def medZ (P : Fin n → Division 4) : ℝ := pmed fun i => cz (P i).share

theorem feasible (hn : 0 < n) (P : Fin n → Division 4) (j : Fin 4) :
    0 ≤ 1 / 4 + cube (medX P) (medY P) (medZ P) j := by
  rw [cube_eq_sgn]
  have := feasible_signs hn (x := fun i => cx (P i).share) (y := fun i => cy (P i).share)
    (z := fun i => cz (P i).share) (sgn_cases j 0) (sgn_cases j 1) (sgn_cases j 2) fun i => by
      have h := (P i).share_nonneg j
      rw [share_eq, cube_eq_sgn] at h
      linarith
  simp only [medX, medY, medZ]
  linarith

/-- The division with the cube coordinates `a`, `b` and `c`, given that its shares are
nonnegative. -/
def ofCube (a b c : ℝ) (h : ∀ j, 0 ≤ 1 / 4 + cube a b c j) : Division 4 where
  share j := 1 / 4 + cube a b c j
  share_nonneg := h
  sum_share := by
    simp only [Fin.sum_univ_four, cube]
    simp
    ring

/-- The cube median: in each cube coordinate the median of the reports and the phantoms. -/
def cubeMedian (hn : 0 < n) (P : Fin n → Division 4) : Division 4 :=
  ofCube (medX P) (medY P) (medZ P) (feasible hn P)

theorem diff_ofCube (p : Division 4) {a b c : ℝ} (h : ∀ j, 0 ≤ 1 / 4 + cube a b c j) :
    p.diff (ofCube a b c h) = cubeVec (cx p.share - a) (cy p.share - b) (cz p.share - c) := by
  apply Subtype.ext
  funext j
  have hp := share_eq p j
  change p.share j - (1 / 4 + cube a b c j) = _
  rw [hp]
  fin_cases j <;> simp [cubeVec, cube] <;> ring

/-! ## The properties -/

section Properties

variable (N : Seminorm ℝ (diffSpace 4))
  (hN : ∀ (σ : Equiv.Perm (Fin 4)) (v w : diffSpace 4), (∀ j, w.1 j = v.1 (σ j)) → N w = N v)

/-- The environment with `n` voters, four projects and the norm `N`. -/
abbrev env4 (n : ℕ) (N : Seminorm ℝ (diffSpace 4)) : Environment where
  numVoters := n
  numProjects := 4
  norm := N

include hN in
theorem cubeMedian_strategyProof (hn : 0 < n) :
    (env4 n N).StrategyProof (cubeMedian hn) := by
  intro P i r
  simp only [Environment.disutility, cubeMedian, diff_ofCube]
  have hupd : ∀ j, j ≠ i → Function.update P i r j = P j := fun j hj =>
    Function.update_of_ne hj r P
  refine norm_cubeVec_mono N hN ?_ ?_ ?_
  · exact abs_sub_pmed_le hn (x := fun j => cx (P j).share) i fun j hj => by
      simp only [hupd j hj]
  · exact abs_sub_pmed_le hn (x := fun j => cy (P j).share) i fun j hj => by
      simp only [hupd j hj]
  · exact abs_sub_pmed_le hn (x := fun j => cz (P j).share) i fun j hj => by
      simp only [hupd j hj]

theorem ofCube_ext {a b c a' b' c' : ℝ} (h : ∀ j, 0 ≤ 1 / 4 + cube a b c j)
    (h' : ∀ j, 0 ≤ 1 / 4 + cube a' b' c' j) (ha : a = a') (hb : b = b') (hc : c = c') :
    ofCube a b c h = ofCube a' b' c' h' := by
  subst ha hb hc
  rfl

theorem cubeMedian_unanimous (hn : 0 < n) : (env4 n N).Unanimous (cubeMedian hn) := by
  intro p
  have ex := pmed_const (n := n) hn (cx_mem p).1 (cx_mem p).2
  have ey := pmed_const (n := n) hn (cy_mem p).1 (cy_mem p).2
  have ez := pmed_const (n := n) hn (cz_mem p).1 (cz_mem p).2
  ext j
  change 1 / 4 + cube (medX fun _ => p) (medY fun _ => p) (medZ fun _ => p) j = p.share j
  simp only [medX, medY, medZ, ex, ey, ez]
  exact (share_eq p j).symm

theorem cubeMedian_anonymous (hn : 0 < n) : (env4 n N).Anonymous (cubeMedian hn) := by
  intro P σ
  exact ofCube_ext _ _ (pmed_perm hn (fun i => cx (P i).share) σ)
    (pmed_perm hn (fun i => cy (P i).share) σ) (pmed_perm hn (fun i => cz (P i).share) σ)

theorem unit_cube (j : Fin 4) :
    (cx (unitDivision j).share = 1 ∨ cx (unitDivision j).share = -1) ∧
      (cy (unitDivision j).share = 1 ∨ cy (unitDivision j).share = -1) ∧
      (cz (unitDivision j).share = 1 ∨ cz (unitDivision j).share = -1) := by
  fin_cases j <;> simp [cx, cy, cz, unitDivision]

theorem cubeMedian_proportional (hn : 0 < n) : (env4 n N).Proportional (cubeMedian hn) := by
  intro P hP j
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : ∀ i, (cx (P i).share = 1 ∨ cx (P i).share = -1) ∧
      (cy (P i).share = 1 ∨ cy (P i).share = -1) ∧
      (cz (P i).share = 1 ∨ cz (P i).share = -1) := by
    intro i
    obtain ⟨k, hk⟩ := hP i
    rw [hk]
    exact unit_cube k
  have ex : medX P = (∑ i, cx (P i).share) / n := pmed_signs hn fun i => (hs i).1
  have ey : medY P = (∑ i, cy (P i).share) / n := pmed_signs hn fun i => (hs i).2.1
  have ez : medZ P = (∑ i, cz (P i).share) / n := pmed_signs hn fun i => (hs i).2.2
  change 1 / 4 + cube (medX P) (medY P) (medZ P) j = 1 / (n : ℝ) * ∑ i, (P i).share j
  rw [ex, ey, ez, cube_eq_sgn]
  have e : ∀ i, (P i).share j =
      (1 + sgn j 0 * cx (P i).share + sgn j 1 * cy (P i).share + sgn j 2 * cz (P i).share) / 4 :=
    fun i => (share_eq (P i) j).trans (cube_eq_sgn _ _ _ j)
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

end Properties

end LoopGT.BudgetAggregation.ProportionalUnanimousFourProjectsProof
