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

/-! ## Functions of two reports -/

/-- What the dictatorship lemma needs of the function `f` of two reports: the outcome is on the
segment between the reports, and neither report can be replaced to advantage. -/
structure TwoReports (E : Environment)
    (f : Division E.numProjects → Division E.numProjects → Division E.numProjects) : Prop where
  /-- The outcome is on the segment between the reports. -/
  mem_segment : ∀ p q, (f p q).share ∈ segment ℝ p.share q.share
  /-- The first report cannot be replaced to advantage. -/
  left : ∀ p p' q, E.disutility p (f p q) ≤ E.disutility p (f p' q)
  /-- The second report cannot be replaced to advantage. -/
  right : ∀ p q q', E.disutility q (f p q) ≤ E.disutility q (f p q')

namespace TwoReports

variable {f : Division E.numProjects → Division E.numProjects → Division E.numProjects}

theorem swap (hf : E.TwoReports f) : E.TwoReports fun p q => f q p where
  mem_segment p q := segment_symm ℝ q.share p.share ▸ hf.mem_segment q p
  left p p' q := hf.right q p p'
  right p q q' := hf.left q q' p

theorem self (hf : E.TwoReports f) (p : Division E.numProjects) : f p p = p := by
  have h := hf.mem_segment p p
  rw [segment_same] at h
  exact Division.ext h

/-- If the first report wins against `v`, it wins against every report that is closer to `v` than
the first report is. -/
theorem left_wins_of_near (hf : E.TwoReports f) {u v w : Division E.numProjects} (h : f u v = u)
    (hw : E.disutility v w < E.disutility v u) : f u w = u := by
  obtain ⟨t, h0, h1, ht⟩ := Division.exists_mix (hf.mem_segment u w)
  have h2 := hf.right u v w
  rw [h, ht] at h2
  have h3 := h2.trans (disutility_mix_le v u w t h0 h1)
  have ht0 : t = 0 := by
    by_contra hne
    have : 0 < t := h0.lt_of_ne (Ne.symm hne)
    nlinarith
  subst ht0
  rw [ht]
  ext j
  simp [Division.mix]

theorem continuous_norm_add_smul (a b : diffSpace E.numProjects) :
    Continuous fun s : ℝ => E.norm (a + s • b) := by
  refine (LipschitzWith.of_dist_le_mul (K := (E.norm b).toNNReal) fun s t => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (apply_nonneg _ _)]
  have h : a + s • b - (a + t • b) = (s - t) • b := by
    rw [add_sub_add_left_eq_sub]
    exact (sub_smul s t b).symm
  refine (abs_sub_map_le_sub E.norm _ _).trans (le_of_eq ?_)
  rw [h, map_smul_eq_mul, Real.norm_eq_abs, mul_comm]

/-- If the first report `u` wins against `v`, it wins against `w` whenever `u` is off the segment
`[v, w]`: go from `v` to `w` in steps shorter than the distance from `u` to the segment. -/
theorem left_wins_of_notMem_segment (hf : E.TwoReports f) (hV : E.Valid)
    {u v w : Division E.numProjects} (h : f u v = u) (hu : u.share ∉ segment ℝ v.share w.share) :
    f u w = u := by
  have hdist : ∀ (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1),
      E.disutility u (v.mix w s h0 h1) = E.norm (u.diff v + s • v.diff w) := by
    intro s h0 h1
    rw [disutility, Division.diff_mix, ← Division.diff_add_diff u v w, smul_add, ← add_assoc,
      ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (zero_le_one' ℝ))
    (continuous_norm_add_smul (u.diff v) (v.diff w)).continuousOn
  have hδ : 0 < E.norm (u.diff v + s • v.diff w) := by
    rw [← hdist s hs0 hs1]
    refine hV.disutility_pos fun heq => hu ?_
    rw [heq]
    exact Division.mix_mem_segment v w s hs0 hs1
  set δ := E.norm (u.diff v + s • v.diff w)
  obtain ⟨N, hN⟩ := exists_nat_gt (E.disutility v w / δ)
  have hN0 : (0 : ℝ) < N := (div_nonneg (disutility_nonneg v w) hδ.le).trans_lt hN
  have hstep : E.disutility v w / N < δ := by
    rw [div_lt_iff₀ hδ] at hN
    rw [div_lt_iff₀ hN0]
    linarith
  have hwalk : ∀ k : ℕ, ∀ (h0 : (0 : ℝ) ≤ k / N) (h1 : (k : ℝ) / N ≤ 1),
      f u (v.mix w (k / N) h0 h1) = u := by
    intro k
    induction k with
    | zero =>
      intro h0 h1
      have hv : v.mix w ((0 : ℕ) / N) h0 h1 = v := by
        ext j
        simp [Division.mix]
      rw [hv, h]
    | succ k ih =>
      intro h0 h1
      have h0' : (0 : ℝ) ≤ k / N := by positivity
      have hle : (k : ℝ) / N ≤ (k + 1 : ℕ) / N := by
        gcongr
        simp
      refine hf.left_wins_of_near (ih h0' (hle.trans h1)) ?_
      have hd : (v.mix w (k / N) h0' (hle.trans h1)).diff (v.mix w ((k + 1 : ℕ) / N) h0 h1) =
          (1 / N : ℝ) • v.diff w := by
        ext j
        simp only [Division.diff, Division.mix, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      rw [disutility_comm _ u, disutility, hd, map_smul_eq_mul, Real.norm_of_nonneg (by positivity),
        hdist]
      calc 1 / (N : ℝ) * E.norm (v.diff w) = E.disutility v w / N := by
            rw [disutility]
            ring
        _ < δ := hstep
        _ ≤ _ := hs ⟨h0', hle.trans h1⟩
  have h1 : (N : ℝ) / N ≤ 1 := (div_self hN0.ne').le
  have hw : v.mix w (N / N) (by positivity) h1 = w := by
    ext j
    simp [Division.mix, div_self hN0.ne']
  rw [← hw]
  exact hwalk N _ h1

/-- If the first report `u` wins against one other report, it wins against all. -/
theorem left_wins (hf : E.TwoReports f) (hV : E.Valid) (hm : 3 ≤ E.numProjects)
    {u v : Division E.numProjects} (h : f u v = u) (huv : u ≠ v) (w : Division E.numProjects) :
    f u w = u := by
  by_cases hwu : w = u
  · rw [hwu]
    exact hf.self u
  by_cases hu : u.share ∈ segment ℝ v.share w.share
  · obtain ⟨z, -, hz⟩ := exists_notMem_line hm u v
    have h1 : f u z = u := hf.left_wins_of_notMem_segment hV h fun hmem => by
      obtain ⟨t, ht⟩ := exists_line huv hmem
      exact hz t ht
    refine hf.left_wins_of_notMem_segment hV h1 fun hmem => ?_
    obtain ⟨t, ht⟩ := exists_line huv hu
    obtain ⟨s, hs⟩ := exists_line (Ne.symm hwu) (segment_symm ℝ z.share w.share ▸ hmem)
    refine hz (s * t) ?_
    rw [hs, ht, add_sub_cancel_left, smul_smul]
  · exact hf.left_wins_of_notMem_segment hV h hu

/-- If the second report `v` wins against one other report, it wins against all. -/
theorem right_wins (hf : E.TwoReports f) (hV : E.Valid) (hm : 3 ≤ E.numProjects)
    {u v : Division E.numProjects} (h : f u v = v) (huv : u ≠ v) (w : Division E.numProjects) :
    f w v = v :=
  hf.swap.left_wins hV hm h (Ne.symm huv) w

/-- The outcome is one of the two reports. -/
theorem eq_or_eq (hf : E.TwoReports f) (hV : E.Valid) (hm : 3 ≤ E.numProjects)
    (a b : Division E.numProjects) : f a b = a ∨ f a b = b := by
  -- An outcome that neither voter reports wins as either report, against every other.
  have key : ∀ p q, f p q ≠ p → f p q ≠ q →
      ∀ w, f (f p q) w = f p q ∧ f w (f p q) = f p q := by
    intro p q hp hq w
    have h1 : f (f p q) q = f p q := by
      have h := hf.left (f p q) p q
      rw [disutility_self] at h
      exact (hV.eq_of_disutility_eq_zero (h.antisymm (disutility_nonneg _ _))).symm
    have h2 : f p (f p q) = f p q := by
      have h := hf.right p (f p q) q
      rw [disutility_self] at h
      exact (hV.eq_of_disutility_eq_zero (h.antisymm (disutility_nonneg _ _))).symm
    exact ⟨hf.left_wins hV hm h1 hq w, hf.right_wins hV hm h2 (Ne.symm hp) w⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hxa, hxb⟩ := hcon
  have hx := key a b hxa hxb
  set x := f a b with hxdef
  obtain ⟨z, hza, hz⟩ := exists_notMem_line hm a x
  have hzx : z ≠ x := by
    rintro rfl
    exact hz 1 (by simp)
  have hya : f a z ≠ a := fun h => hxa ((hx a).2.symm.trans (hf.left_wins hV hm h hza.symm x))
  have hyz : f a z ≠ z := fun h =>
    hzx ((hf.right_wins hV hm h hza.symm x).symm.trans (hx z).1)
  have hyx : f a z = x := ((key a z hya hyz x).1).symm.trans (hx (f a z)).2
  have hmem := hf.mem_segment a z
  rw [hyx] at hmem
  obtain ⟨t, h0, h1, ht⟩ := Division.exists_mix hmem
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hxa
    rw [ht]
    ext j
    simp [Division.mix]
  refine hz t⁻¹ ?_
  have hj : ∀ j, x.share j = (1 - t) * a.share j + t * z.share j := fun j =>
    congrFun (congrArg Division.share ht) j
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [hj j]
  field_simp
  ring

/-- [BXL27], Lemma 4: if the first report wins against one other report, it always wins. -/
theorem left_dictates (hf : E.TwoReports f) (hV : E.Valid) (hm : 3 ≤ E.numProjects)
    {a b : Division E.numProjects} (hab : a ≠ b) (h : f a b = a) (p q : Division E.numProjects) :
    f p q = p := by
  have ha := hf.left_wins hV hm h hab
  have hne : ∀ p q, q ≠ a → f p q = p := by
    intro p q hq
    rcases hf.eq_or_eq hV hm p q with h' | h'
    · exact h'
    · by_cases hpq : p = q
      · rw [h', hpq]
      · exact absurd ((hf.right_wins hV hm h' hpq a).symm.trans (ha q)) hq
  by_cases hq : q = a
  · by_cases hp : p = a
    · rw [hp, hq]
      exact hf.self a
    · obtain ⟨z, hzp, hz⟩ := exists_notMem_line hm p a
      have hza : z ≠ a := by
        rintro rfl
        exact hz 1 (by simp)
      exact hf.left_wins hV hm (hne p z hza) hzp.symm q
  · exact hne p q hq

/-- [BXL27], Lemma 5: one of the two reports always wins. -/
theorem dictatorship (hf : E.TwoReports f) (hV : E.Valid) (hm : 3 ≤ E.numProjects) :
    (∀ p q, f p q = p) ∨ ∀ p q, f p q = q := by
  obtain ⟨b, hb, -⟩ := exists_notMem_line hm (unitDivision ⟨0, hV.numProjects_pos⟩)
    (unitDivision ⟨0, hV.numProjects_pos⟩)
  rcases hf.eq_or_eq hV hm (unitDivision ⟨0, hV.numProjects_pos⟩) b with h | h
  · exact Or.inl (hf.left_dictates hV hm hb.symm h)
  · exact Or.inr fun p q => hf.swap.left_dictates hV hm hb h q p

end TwoReports

end Environment

end LoopGT.BudgetAggregation
