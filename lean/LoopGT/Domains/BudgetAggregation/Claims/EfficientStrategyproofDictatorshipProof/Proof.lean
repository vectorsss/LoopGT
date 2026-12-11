module

public import LoopGT.Domains.BudgetAggregation.Claims.EfficientStrategyproofDictatorshipProof
public import LoopGT.Domains.BudgetAggregation.Claims.EfficientStrategyproofDictatorshipProof.Corner
public import LoopGT.Domains.BudgetAggregation.Lemmas.Dictatorship
public import LoopGT.Domains.BudgetAggregation.Lemmas.Lp

/-!
# Solution `efficient_strategyproof_dictatorship_proof`: proof

The conjecture holds: with the `ℓ_2` norm, at least four projects and at least three voters, every
strategy-proof and Pareto efficient mechanism is a dictatorship.

* `dictatorship`: if two blocks of voters report one division each, one of the blocks always wins
  (`StrategyProof.block_dictatorship_of_paretoEfficient`). Take a smallest block that wins against
  all other voters. If it is one voter, she is a dictator. If not, split it into two parts. No part
  wins alone, so any two of the parts and the other voters win against the third: as a mechanism of
  these three blocks, two equal reports decide.
* `no_three_blocks`: such a mechanism of three blocks, seen through a magnifying glass at the
  centre of the simplex, has a majority rule in the plane of the simplex as a limit. That plane has
  dimension `m - 1 ≥ 3`, and there is no such rule (`MajorityRule.false`).
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.EfficientStrategyproofDictatorshipProof

open Filter Topology Environment

/-! ## The plane of the simplex -/

/-- The vectors of `ℝ^m` whose coordinates sum to `0`, with the Euclidean norm. -/
def plane (m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  (Submodule.span ℝ {WithLp.toLp 2 fun _ => (1 : ℝ)})ᗮ

theorem mem_plane {m : ℕ} {v : EuclideanSpace ℝ (Fin m)} : v ∈ plane m ↔ ∑ j, v j = 0 := by
  rw [plane, Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
  simp

theorem finrank_plane {m : ℕ} (hm : 4 ≤ m) : 3 ≤ Module.finrank ℝ (plane m) := by
  let e : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ => (1 : ℝ)
  have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {e})
  have h2 : Module.finrank ℝ (Submodule.span ℝ {e}) ≤ 1 := by
    have h := finrank_span_finset_le_card (R := ℝ) ({e} : Finset (EuclideanSpace ℝ (Fin m)))
    rwa [Finset.coe_singleton, Finset.card_singleton] at h
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have h4 : Module.finrank ℝ (plane m) = Module.finrank ℝ (Submodule.span ℝ {e})ᗮ := rfl
  omega

/-- The vector `v` of the plane, scaled by `l`, stays in the simplex if it starts at the
centre. -/
def Admissible {m : ℕ} (l : ℝ) (v : plane m) : Prop := ∀ j, 0 ≤ 1 / (m : ℝ) + l * v.1 j

open Classical in
/-- The division at the vector `l • v` from the centre of the simplex. -/
def toDivision {m : ℕ} (hm : 0 < m) (l : ℝ) (v : plane m) : Division m :=
  if h : Admissible l v then
    { share := fun j => 1 / (m : ℝ) + l * v.1 j
      share_nonneg := h
      sum_share := by
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, mem_plane.mp v.2]
        simp [hm0] }
  else unitDivision ⟨0, hm⟩

/-- The vector `v` for which the division is at `l • v` from the centre of the simplex. -/
def ofDivision {m : ℕ} (hm : 0 < m) (l : ℝ) (q : Division m) : plane m :=
  ⟨WithLp.toLp 2 fun j => l⁻¹ * (q.share j - 1 / (m : ℝ)), by
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    rw [mem_plane]
    change ∑ j, l⁻¹ * (q.share j - 1 / (m : ℝ)) = 0
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, q.sum_share]
    simp [hm0]⟩

theorem ofDivision_toDivision {m : ℕ} (hm : 0 < m) {l : ℝ} (hl : 0 < l) {v : plane m}
    (hv : Admissible l v) : ofDivision hm l (toDivision hm l v) = v := by
  ext j
  change l⁻¹ * ((toDivision hm l v).share j - 1 / (m : ℝ)) = v.1 j
  rw [toDivision, dite_eq_left hv]
  field_simp
  ring

/-- The distance of two divisions, in the plane. -/
theorem disutility_eq {E : Environment} (hE : E.IsLp 2) (hm : 0 < E.numProjects) {l : ℝ}
    (hl : 0 < l) (p q : Division E.numProjects) :
    E.disutility p q = l * ‖ofDivision hm l p - ofDivision hm l q‖ := by
  have h1 : ‖ofDivision hm l p - ofDivision hm l q‖ =
      √(∑ j, (l⁻¹ * (p.share j - q.share j)) ^ 2) := by
    rw [← Submodule.norm_coe, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    change (l⁻¹ * (p.share j - 1 / _) - l⁻¹ * (q.share j - 1 / _)) ^ 2 = _
    ring
  have h2 : E.disutility p q = √(∑ j, (p.share j - q.share j) ^ 2) := by
    rw [disutility, hE, Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.rpow_two, sq_abs]
    rfl
  rw [h1, h2]
  simp only [mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hl.le),
    ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]

theorem admissible_combination {m : ℕ} {l : ℝ} {p q r : plane m} (hp : Admissible l p)
    (hq : Admissible l q) (hr : Admissible l r) {z : plane m}
    (hz : z ∈ convexHull ℝ {p, q, r}) : Admissible l z := by
  obtain ⟨a, b, c, ha, hb, hc, h1, rfl⟩ := exists_coeff hz
  intro j
  have h : 1 / (m : ℝ) + l * (a • p + b • q + c • r : plane m).1 j =
      a * (1 / (m : ℝ) + l * p.1 j) + b * (1 / (m : ℝ) + l * q.1 j) +
        c * (1 / (m : ℝ) + l * r.1 j) := by
    have h2 : (a • p + b • q + c • r : plane m).1 j = a * p.1 j + b * q.1 j + c * r.1 j := rfl
    have h3 : 1 / (m : ℝ) = (a + b + c) * (1 / (m : ℝ)) := by rw [h1, one_mul]
    rw [h2]
    nth_rewrite 1 [h3]
    ring
  rw [h]
  have := hp j
  have := hq j
  have := hr j
  positivity

theorem eventually_admissible {m : ℕ} (hm : 0 < m) (v : plane m) :
    ∀ᶠ n : ℕ in atTop, Admissible (1 / ((n : ℝ) + 1)) v := by
  refine eventually_all.mpr fun j => ?_
  have h : Tendsto (fun n : ℕ => 1 / (m : ℝ) + 1 / ((n : ℝ) + 1) * v.1 j) atTop
      (𝓝 (1 / (m : ℝ) + 0 * v.1 j)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _).const_add _
  have h0 : 0 < 1 / (m : ℝ) + 0 * v.1 j := by
    rw [zero_mul, add_zero]
    positivity
  exact (h.eventually (lt_mem_nhds h0)).mono fun n hn => hn.le

/-- Some point of the convex hull is closer to all of it than a point outside it. -/
theorem exists_closer {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p q r x : V}
    (hx : x ∉ convexHull ℝ {p, q, r}) :
    ∃ z ∈ convexHull ℝ {p, q, r}, ∀ w ∈ convexHull ℝ {p, q, r}, ‖w - z‖ < ‖w - x‖ := by
  have hK : IsCompact (convexHull ℝ {p, q, r}) := (Set.toFinite _).isCompact_convexHull ℝ
  have hconv : Convex ℝ (convexHull ℝ {p, q, r}) := convex_convexHull ℝ _
  obtain ⟨z, hz, h⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨p, subset_convexHull ℝ _ (by simp)⟩ hK.isComplete hconv x
  rw [norm_eq_iInf_iff_real_inner_le_zero hconv hz] at h
  refine ⟨z, hz, fun w hw => ?_⟩
  have h1 := h w hw
  have h2 : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun he => hx (he ▸ hz))
  have h3 := norm_sub_sq_real (w - z) (x - z)
  rw [sub_sub_sub_cancel_right, real_inner_comm] at h3
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  nlinarith

/-! ## Three blocks -/

/-- With the `ℓ_2` norm and at least four projects, there is no strategy-proof and Pareto
efficient function of three reports in which two equal reports decide. -/
theorem no_three_blocks {E : Environment} (hE : E.IsLp 2) (hm : 4 ≤ E.numProjects)
    {F : Division E.numProjects → Division E.numProjects → Division E.numProjects →
      Division E.numProjects}
    (sp₁ : ∀ p q r p', E.disutility p (F p q r) ≤ E.disutility p (F p' q r))
    (sp₂ : ∀ p q r q', E.disutility q (F p q r) ≤ E.disutility q (F p q' r))
    (sp₃ : ∀ p q r r', E.disutility r (F p q r) ≤ E.disutility r (F p q r'))
    (pe : ∀ p q r z, ¬ (E.disutility p z < E.disutility p (F p q r) ∧
      E.disutility q z < E.disutility q (F p q r) ∧ E.disutility r z < E.disutility r (F p q r)))
    (maj₁₂ : ∀ p q, F p p q = p) (maj₁₃ : ∀ p q, F p q p = p) (maj₂₃ : ∀ p q, F q p p = p) :
    False := by
  have hm0 : 0 < E.numProjects := by omega
  let l : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hl : ∀ n, 0 < l n := fun n => by positivity
  let T : ℕ → plane E.numProjects → Division E.numProjects := fun n => toDivision hm0 (l n)
  let G : ℕ → plane E.numProjects → plane E.numProjects → plane E.numProjects →
      plane E.numProjects := fun n p q r => ofDivision hm0 (l n) (F (T n p) (T n q) (T n r))
  have hT : ∀ {n p}, Admissible (l n) p → ofDivision hm0 (l n) (T n p) = p := fun {n p} h =>
    ofDivision_toDivision hm0 (hl n) h
  have hd : ∀ {n p}, Admissible (l n) p → ∀ q,
      E.disutility (T n p) q = l n * ‖p - ofDivision hm0 (l n) q‖ := fun {n p} h q => by
    rw [disutility_eq hE hm0 (hl n), hT h]
  have hle : ∀ {n p}, Admissible (l n) p → ∀ {q q'},
      E.disutility (T n p) q ≤ E.disutility (T n p) q' →
        ‖p - ofDivision hm0 (l n) q‖ ≤ ‖p - ofDivision hm0 (l n) q'‖ := fun {n p} h {q q'} hq => by
    rw [hd h, hd h] at hq
    exact le_of_mul_le_mul_left hq (hl n)
  have hadm := fun v => eventually_admissible hm0 (m := E.numProjects) v
  obtain ⟨g, hg, -⟩ := exists_limit G
    (fun p q r p' => (hadm p).mono fun n h => hle h (sp₁ _ _ _ _))
    (fun p q r q' => (hadm q).mono fun n h => hle h (sp₂ _ _ _ _))
    (fun p q r r' => (hadm r).mono fun n h => hle h (sp₃ _ _ _ _))
    (fun p q r => by
      filter_upwards [hadm p, hadm q, hadm r] with n hp hq hr
      by_contra hx
      obtain ⟨z, hz, hlt⟩ := exists_closer hx
      have hzT := hT (admissible_combination hp hq hr hz)
      have key : ∀ {w}, Admissible (l n) w → w ∈ convexHull ℝ {p, q, r} →
          E.disutility (T n w) (T n z) <
            E.disutility (T n w) (F (T n p) (T n q) (T n r)) := fun {w} hw hmem => by
        rw [hd hw, hd hw, hzT]
        exact mul_lt_mul_of_pos_left (hlt w hmem) (hl n)
      exact pe _ _ _ (T n z) ⟨key hp (subset_convexHull ℝ _ (by simp)),
        key hq (subset_convexHull ℝ _ (by simp)), key hr (subset_convexHull ℝ _ (by simp))⟩)
    (fun p q => (hadm p).mono fun n h => by
      change ofDivision hm0 (l n) (F (T n p) (T n p) (T n q)) = p
      rw [maj₁₂, hT h])
    (fun p q => (hadm p).mono fun n h => by
      change ofDivision hm0 (l n) (F (T n p) (T n q) (T n p)) = p
      rw [maj₁₃, hT h])
    (fun p q => (hadm p).mono fun n h => by
      change ofDivision hm0 (l n) (F (T n q) (T n p) (T n p)) = p
      rw [maj₂₃, hT h])
  exact hg.false (finrank_plane hm)

/-! ## The dictator -/

/-- With the `ℓ_2` norm and at least four projects, every strategy-proof and Pareto efficient
mechanism is a dictatorship, for any number of voters. -/
theorem dictatorship {E : Environment} (hV : E.Valid) (hE : E.IsLp 2) (hm : 4 ≤ E.numProjects)
    {A : E.Mechanism} (hA : E.StrategyProof A) (hP : E.ParetoEfficient A) :
    E.Dictatorship A := by
  have hc : E.StrictlyConvex := hE.strictlyConvex one_lt_two
  have hU : E.Unanimous A := hP.unanimous hV
  have hB := hA.block_dictatorship_of_paretoEfficient hV hc hP (by omega)
  let W : Set (Finset (Fin E.numVoters)) := {S | ∀ p q, A (E.block S p q) = p}
  have huniv : Finset.univ ∈ W := fun p q => by
    have h : E.block Finset.univ p q = fun _ => p := by
      ext k : 1
      simp [block]
    rw [h, hU p]
  obtain ⟨S, hS, hmin⟩ := (wellFounded_lt (α := Finset (Fin E.numVoters))).has_min W ⟨_, huniv⟩
  have hlose : ∀ T, T < S → ∀ p q, A (E.block T p q) = q := fun T hT =>
    (hB T).resolve_left fun h => hmin T h hT
  have hne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    obtain ⟨b, hb, -⟩ := exists_notMem_line (by omega : 3 ≤ E.numProjects)
      (unitDivision ⟨0, hV.numProjects_pos⟩) (unitDivision ⟨0, hV.numProjects_pos⟩)
    have h := hS b (unitDivision ⟨0, hV.numProjects_pos⟩)
    have h1 : E.block ∅ b (unitDivision ⟨0, hV.numProjects_pos⟩) = fun _ =>
        unitDivision ⟨0, hV.numProjects_pos⟩ := by
      ext k : 1
      simp [block]
    rw [h1, hU] at h
    exact hb h.symm
  obtain ⟨D, hD⟩ := hne
  by_cases hSD : S = {D}
  · refine ⟨D, fun P => ?_⟩
    have h := hA.le_of_agree (P := E.block {D} (P D) (A P)) (P' := P) (p := A P) fun i => by
      by_cases hi : i = D
      · exact Or.inl (by simp [block, hi])
      · exact Or.inr (by simp [block, hi])
    rw [← hSD, hS, disutility_self] at h
    exact hV.eq_of_disutility_eq_zero (h.antisymm (disutility_nonneg _ _))
  exfalso
  have hDS : {D} < S := lt_of_le_of_ne (Finset.singleton_subset_iff.mpr hD) (Ne.symm hSD)
  have hTS : S.erase D < S := Finset.erase_ssubset hD
  -- The voter `D` reports `p`, the others in `S` report `q`, and all other voters `r`.
  let f : Division E.numProjects → Division E.numProjects → Division E.numProjects → E.Profile :=
    fun p q r i => if i = D then p else if i ∈ S then q else r
  refine no_three_blocks hE hm (F := fun p q r => A (f p q r)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p q r p'
    refine hA.le_of_agree fun i => ?_
    by_cases hi : i = D <;> simp [f, hi]
  · intro p q r q'
    refine hA.le_of_agree fun i => ?_
    by_cases hi : i = D <;> by_cases hiS : i ∈ S <;> simp [f, hi, hiS]
  · intro p q r r'
    refine hA.le_of_agree fun i => ?_
    by_cases hi : i = D <;> by_cases hiS : i ∈ S <;> simp [f, hi, hiS]
  · rintro p q r z ⟨hp, hq, hr⟩
    have hlt : ∀ i, E.disutility (f p q r i) z < E.disutility (f p q r i) (A (f p q r)) := by
      intro i
      have h : f p q r i = p ∨ f p q r i = q ∨ f p q r i = r := by
        by_cases hi : i = D <;> by_cases hiS : i ∈ S <;> simp [f, hi, hiS]
      rcases h with h | h | h <;> rw [h] <;> assumption
    exact hP (f p q r) ⟨z, fun i => (hlt i).le, ⟨0, hV.numVoters_pos⟩, hlt _⟩
  · intro p q
    have h : f p p q = E.block S p q := by
      ext i : 1
      by_cases hi : i = D
      · simp [f, block, hi, hD]
      · simp [f, block, hi]
    change A (f p p q) = p
    rw [h, hS]
  · intro p q
    have h : f p q p = E.block (S.erase D) q p := by
      ext i : 1
      by_cases hi : i = D <;> simp [f, block, hi]
    change A (f p q p) = p
    rw [h, hlose _ hTS]
  · intro p q
    have h : f q p p = E.block {D} q p := by
      ext i : 1
      by_cases hi : i = D <;> simp [f, block, hi]
    change A (f q p p) = p
    rw [h, hlose _ hDS]

theorem solution : Stmt_solution := by
  refine ⟨⟨lpEnvironment 3 4 2 one_le_two, lpEnvironment_valid (by norm_num) (by norm_num) _,
    lpEnvironment_isLp 3 4 _, le_rfl, le_rfl⟩, fun E hV hE A hA => ?_⟩
  exact hA.2.2 (dictatorship hV hE.1 hE.2.1 hA.1 hA.2.1)

end LoopGT.BudgetAggregation.EfficientStrategyproofDictatorshipProof
