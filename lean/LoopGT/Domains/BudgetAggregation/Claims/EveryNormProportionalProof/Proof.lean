module

public import LoopGT.Domains.BudgetAggregation.Claims.EveryNormProportionalProof
public import LoopGT.Domains.BudgetAggregation.Lemmas.Geometry

/-!
# Solution `every_norm_proportional_proof`: proof

The conjecture holds: for every norm, at least three projects and at least three voters, no
mechanism is strategy-proof, Pareto efficient and proportional.

Take three unit divisions `o`, `a`, `b` with `d(o, b) ≤ d(o, a) ≤ d(a, b)`: the points `a` and `b`
are the ends of a longest side of a triangle. Only two voters, `i` and `j`, ever report something
else than `o`, and at least one other voter stays at `o`. Let `w = 1 / n`.

* `exists_outcome`: if voter `i` alone leaves `o`, she can reach an outcome at any distance
  `t ≤ w d(o, a)` from `o`, within `w d(o, a) - t` of the outcome `(1 - w) o + w a` that she gets
  with the report `a`. The same holds for voter `j` and `b`.
* `farther_wins`: if voter `j` alone can reach the outcome `q`, then the outcome is `q` whenever
  `j` reports `q` and `i` reports a division `p` closer to `o`. For `i` at `o` would not want the
  outcome to be closer to `o` than `q`, and all other points of the segment from `p` to `q` are.
* `false_of_triangle`: let `j` reach `q` at the distance `3 τ / 4`, and `i` reach `p'` at the
  distance `τ = w d(o, b)`. Voter `i` with the ideal `p = (o + 2 p') / 3` gets `q`, and could get
  `p'`. So `d(p, q) ≤ d(p, p') = τ / 3`. Hence `q` and `p'` are too close to each other, and so are
  `(1 - w) o + w a` and `(1 - w) o + w b`, whose distance is `w d(a, b)`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.EveryNormProportionalProof

open Environment

variable {E : Environment}

/-! ## Distances on segments -/

theorem disutility_mix_mix (o a : Division E.numProjects) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    E.disutility (o.mix a s hs0 hs1) (o.mix a t ht0 ht1) = |s - t| * E.disutility o a := by
  have h : (o.mix a s hs0 hs1).diff (o.mix a t ht0 ht1) = (t - s) • o.diff a := by
    ext c
    simp only [Division.diff, Division.mix, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [disutility, h, map_smul_eq_mul, Real.norm_eq_abs, abs_sub_comm]
  rfl

theorem disutility_mix_same (o a b : Division E.numProjects) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    E.disutility (o.mix a w h0 h1) (o.mix b w h0 h1) = w * E.disutility a b := by
  have h : (o.mix a w h0 h1).diff (o.mix b w h0 h1) = w • a.diff b := by
    ext c
    simp only [Division.diff, Division.mix, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [disutility, h, map_smul_eq_mul, Real.norm_of_nonneg h0]
  rfl

/-! ## Two voters against the others -/

/-- The profile at which voter `i` reports `p`, voter `j` reports `q` and all others `o`. -/
def prof (E : Environment) (o : Division E.numProjects) (i j : Fin E.numVoters)
    (p q : Division E.numProjects) : E.Profile :=
  fun k => if k = i then p else if k = j then q else o

variable {o : Division E.numProjects} {i j k : Fin E.numVoters} {A : E.Mechanism}

theorem prof_swap (hij : i ≠ j) (p q : Division E.numProjects) :
    prof E o i j p q = prof E o j i q p := by
  funext l
  by_cases h1 : l = i
  · subst h1
    simp [prof, hij]
  · simp [prof, h1]

/-- Voter `i` does not gain by another report. -/
theorem prof_strategyProof (hA : E.StrategyProof A) (p q r : Division E.numProjects) :
    E.disutility p (A (prof E o i j p q)) ≤ E.disutility p (A (prof E o i j r q)) := by
  have h := hA (prof E o i j p q) i r
  have hu : Function.update (prof E o i j p q) i r = prof E o i j r q := by
    funext l
    by_cases h1 : l = i
    · subst h1
      simp [prof]
    · simp [prof, h1]
  have hp : prof E o i j p q i = p := by simp [prof]
  rwa [hu, hp] at h

/-- An efficient outcome is not worse than a division `y` for all, and strictly so for voter `k`. -/
theorem prof_efficient (hA : E.ParetoEfficient A) (hki : k ≠ i) (hkj : k ≠ j)
    {p q y : Division E.numProjects}
    (hp : E.disutility p y ≤ E.disutility p (A (prof E o i j p q)))
    (hq : E.disutility q y ≤ E.disutility q (A (prof E o i j p q)))
    (ho : E.disutility o y < E.disutility o (A (prof E o i j p q))) : False := by
  refine hA (prof E o i j p q) ⟨y, fun l => ?_, k, ?_⟩
  · by_cases h1 : l = i
    · simpa [prof, h1] using hp
    · by_cases h2 : l = j
      · have hji : j ≠ i := h2 ▸ h1
        simpa [prof, h2, hji] using hq
      · simpa [prof, h1, h2] using ho.le
  · simpa [prof, hki, hkj] using ho

/-- If voter `i` alone leaves `o`, then the outcome is metrically between `o` and her report. -/
theorem outcome_between (hA : E.ParetoEfficient A) (hki : k ≠ i) (hkj : k ≠ j)
    (p : Division E.numProjects) :
    E.disutility p (A (prof E o i j p o)) + E.disutility o (A (prof E o i j p o)) =
      E.disutility o p := by
  set x := A (prof E o i j p o) with hx
  refine le_antisymm ?_ ?_
  · by_contra hcon
    push Not at hcon
    have hpx : 0 ≤ E.disutility p x := disutility_nonneg p x
    -- a point of the segment as far from `p` as `x`, or `o` itself
    rcases le_or_gt (E.disutility o p) (E.disutility p x) with h | h
    · have hox : 0 < E.disutility o x := by
        refine (disutility_nonneg o x).lt_of_ne fun h0 => ?_
        have h1 := disutility_triangle p o x
        rw [disutility_comm p o] at h1
        linarith
      exact prof_efficient hA hki hkj (y := o) (by rw [← hx, disutility_comm p o]; exact h)
        (by rw [← hx, disutility_self]; exact hox.le) (by rw [← hx, disutility_self]; exact hox)
    · have hD : 0 < E.disutility p o := by rw [disutility_comm]; exact hpx.trans_lt h
      have h0 : 0 ≤ E.disutility p x / E.disutility p o := div_nonneg hpx hD.le
      have h1 : E.disutility p x / E.disutility p o ≤ 1 := by
        rw [div_le_one hD, disutility_comm p o]
        exact h.le
      have ho : E.disutility o (p.mix o _ h0 h1) < E.disutility o x := by
        rw [disutility_mix_right, sub_mul, one_mul, disutility_comm o p,
          div_mul_cancel₀ _ hD.ne']
        rw [disutility_comm o p] at hcon
        linarith
      refine prof_efficient hA hki hkj (y := p.mix o _ h0 h1) ?_ ho.le ho
      rw [disutility_mix_left, div_mul_cancel₀ _ hD.ne']
  · have h := disutility_triangle o x p
    rw [disutility_comm x p] at h
    linarith

/-- If voter `j` alone can reach `q`, then she gets `q` whenever voter `i` reports a division that
is closer to `o` than `q` is. -/
theorem farther_wins (hV : E.Valid) (hS : E.StrategyProof A) (hP : E.ParetoEfficient A)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) {p q r : Division E.numProjects}
    (hq : A (prof E o i j o r) = q) (hpq : E.disutility o p < E.disutility o q) :
    A (prof E o i j p q) = q := by
  -- alone, voter `j` gets `q` with the report `q`
  have hq' : A (prof E o i j o q) = q := by
    have h := prof_strategyProof (o := o) (i := j) (j := i) hS q o r
    rw [← prof_swap hij, ← prof_swap hij, hq, disutility_self] at h
    exact (hV.eq_of_disutility_eq_zero (le_antisymm h (disutility_nonneg _ _))).symm
  have hfar : E.disutility o q ≤ E.disutility o (A (prof E o i j p q)) := by
    have h := prof_strategyProof (o := o) (i := i) (j := j) hS o q p
    rwa [hq'] at h
  set x := A (prof E o i j p q) with hx
  by_contra hne
  have hqx : 0 < E.disutility q x := hV.disutility_pos (Ne.symm hne)
  have hD : 0 < E.disutility p q := hV.disutility_pos fun h => by
    rw [h] at hpq
    exact lt_irrefl _ hpq
  have htri : E.disutility p q ≤ E.disutility p x + E.disutility q x := by
    have h := disutility_triangle p x q
    rwa [disutility_comm x q] at h
  -- a point of the segment from `p` to `q`, other than `q`
  let l : ℝ := max 0 (1 - E.disutility q x / E.disutility p q)
  have h0 : 0 ≤ l := le_max_left _ _
  have h1 : l < 1 := max_lt one_pos (sub_lt_self _ (div_pos hqx hD))
  refine prof_efficient (o := o) (p := p) (q := q) hP hki hkj (y := p.mix q l h0 h1.le) ?_ ?_ ?_
  · rw [← hx, disutility_mix_left, ← le_div_iff₀ hD]
    refine max_le (div_nonneg (disutility_nonneg _ _) hD.le) ?_
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hD, one_mul]
    exact htri
  · rw [← hx, disutility_mix_right, disutility_comm q p, ← le_div_iff₀ hD, sub_le_comm]
    exact le_max_right _ _
  · rw [← hx]
    refine (disutility_mix_le o p q l h0 h1.le).trans_lt (lt_of_lt_of_le ?_ hfar)
    have := mul_lt_mul_of_pos_left hpq (sub_pos.mpr h1)
    linarith

/-- If voter `i` gets `(1 - w) o + w a` with the report `a` and all others at `o`, then she can get
an outcome at any distance `t ≤ w d(o, a)` from `o`, close to that one. -/
theorem exists_outcome (hS : E.StrategyProof A) (hP : E.ParetoEfficient A) (hki : k ≠ i)
    (hkj : k ≠ j) {a : Division E.numProjects} {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ha : A (prof E o i j a o) = o.mix a w hw0 hw1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ w * E.disutility o a) :
    ∃ p, E.disutility o (A (prof E o i j p o)) = t ∧
      E.disutility (A (prof E o i j p o)) (o.mix a w hw0 hw1) ≤ w * E.disutility o a - t := by
  let c : Set.Icc (0 : ℝ) w → Division E.numProjects :=
    fun s => o.mix a s.1 s.2.1 (s.2.2.trans hw1)
  let f : Set.Icc (0 : ℝ) w → ℝ := fun s => E.disutility (c s) (A (prof E o i j (c s) o))
  let g : Set.Icc (0 : ℝ) w → ℝ := fun s => E.disutility o (A (prof E o i j (c s) o))
  have hL : 0 ≤ E.disutility o a := disutility_nonneg _ _
  have hfg : ∀ s, f s + g s = s.1 * E.disutility o a := fun s => by
    rw [← disutility_mix_left o a s.1 s.2.1 (s.2.2.trans hw1)]
    exact outcome_between hP hki hkj (c s)
  have hc : ∀ s s', E.disutility (c s) (c s') = |s.1 - s'.1| * E.disutility o a :=
    fun s s' => disutility_mix_mix o a _ _ _ _
  have hf : ∀ s s', f s ≤ f s' + |s.1 - s'.1| * E.disutility o a := fun s s' => by
    have h1 := prof_strategyProof (o := o) (i := i) (j := j) hS (c s) o (c s')
    have h2 := disutility_triangle (c s) (c s') (A (prof E o i j (c s') o))
    rw [hc] at h2
    change E.disutility (c s) (A (prof E o i j (c s) o)) ≤
      E.disutility (c s') (A (prof E o i j (c s') o)) + _
    linarith
  have hg : Continuous g := by
    refine (LipschitzWith.of_dist_le_mul (K := (2 * E.disutility o a).toNNReal)
      fun s s' => ?_).continuous
    rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    have e1 := hf s s'
    have e2 := hf s' s
    rw [abs_sub_comm s'.1 s.1] at e2
    have e3 := hfg s
    have e4 := hfg s'
    have e5 := mul_le_mul_of_nonneg_right (le_abs_self (s.1 - s'.1)) hL
    have e6 := mul_le_mul_of_nonneg_right (neg_abs_le (s.1 - s'.1)) hL
    rw [abs_le]
    constructor <;> linarith
  have hw : f ⟨w, hw0, le_rfl⟩ = 0 := by
    have h := prof_strategyProof (o := o) (i := i) (j := j) hS (o.mix a w hw0 hw1) o a
    rw [ha, disutility_self] at h
    exact le_antisymm h (disutility_nonneg _ _)
  have : PreconnectedSpace (Set.Icc (0 : ℝ) w) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨s, hs⟩ : t ∈ Set.range g := by
    refine mem_range_of_exists_le_of_exists_ge hg ⟨⟨0, le_rfl, hw0⟩, ?_⟩ ⟨⟨w, hw0, le_rfl⟩, ?_⟩
    · have h1 := hfg ⟨0, le_rfl, hw0⟩
      have h2 : 0 ≤ f ⟨0, le_rfl, hw0⟩ := disutility_nonneg _ _
      rw [zero_mul] at h1
      linarith
    · have h1 := hfg ⟨w, hw0, le_rfl⟩
      rw [hw] at h1
      linarith
  refine ⟨c s, hs, ?_⟩
  have h1 := disutility_triangle (A (prof E o i j (c s) o)) (c s) (o.mix a w hw0 hw1)
  have h2 := disutility_mix_mix (E := E) o a s.2.1 (s.2.2.trans hw1) hw0 hw1
  rw [abs_of_nonpos (sub_nonpos.mpr s.2.2)] at h2
  rw [disutility_comm _ (c s)] at h1
  have h3 : E.disutility (c s) (A (prof E o i j (c s) o)) + t = s.1 * E.disutility o a := by
    rw [← hs]
    exact hfg s
  have h4 : E.disutility (c s) (o.mix a w hw0 hw1) = -(s.1 - w) * E.disutility o a := h2
  linarith

/-- The contradiction for three divisions such that `a` and `b` are the ends of a longest side. -/
theorem false_of_triangle (hV : E.Valid) (hS : E.StrategyProof A) (hP : E.ParetoEfficient A)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) {a b : Division E.numProjects} (hob : o ≠ b)
    (h1 : E.disutility o b ≤ E.disutility o a) (h2 : E.disutility o a ≤ E.disutility a b)
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (ha : A (prof E o i j a o) = o.mix a w hw.le hw1)
    (hb : A (prof E o i j o b) = o.mix b w hw.le hw1) : False := by
  have hτ : 0 < w * E.disutility o b := mul_pos hw (hV.disutility_pos hob)
  have h1' := mul_le_mul_of_nonneg_left h1 hw.le
  have h2' := mul_le_mul_of_nonneg_left h2 hw.le
  rw [prof_swap hij] at hb
  obtain ⟨r, hr, hr'⟩ := exists_outcome (t := 3 / 4 * (w * E.disutility o b)) hS hP hkj hki
    hw.le hw1 hb (by linarith) (by linarith)
  rw [← prof_swap hij] at hr hr'
  obtain ⟨r', hp, hp'⟩ := exists_outcome (t := w * E.disutility o b) hS hP hki hkj
    hw.le hw1 ha hτ.le h1'
  generalize hq : A (prof E o i j o r) = q at hr hr'
  generalize hx : A (prof E o i j r' o) = p' at hp hp'
  -- with the report `p'`, voter `i` gets `p'`
  have hwin' : A (prof E o i j p' q) = p' := by
    rw [prof_swap hij]
    rw [prof_swap hij] at hx
    exact farther_wins hV hS hP hij.symm hkj hki hx (by rw [hp, hr]; linarith)
  -- with the ideal division `p`, she gets `q`
  have h23 : (0 : ℝ) ≤ 2 / 3 ∧ (2 / 3 : ℝ) ≤ 1 := by norm_num
  set p := o.mix p' (2 / 3) h23.1 h23.2 with hpdef
  have hop : E.disutility o p = 2 / 3 * E.disutility o p' := disutility_mix_left _ _ _ _ _
  have hp'p : E.disutility p' p = (1 - 2 / 3) * E.disutility p' o := disutility_mix_right _ _ _ _ _
  have hwin : A (prof E o i j p q) = q :=
    farther_wins hV hS hP hij hki hkj hq (by rw [hop, hp, hr]; linarith)
  have hsp := prof_strategyProof (o := o) (i := i) (j := j) hS p q p'
  rw [hwin, hwin', disutility_comm p p', hp'p, disutility_comm p' o, hp] at hsp
  rw [disutility_comm p' o, hp] at hp'p
  have t1 := disutility_triangle p' p q
  have t2 := disutility_triangle (o.mix a w hw.le hw1) p' (o.mix b w hw.le hw1)
  have t3 := disutility_triangle p' q (o.mix b w hw.le hw1)
  rw [disutility_mix_same, disutility_comm _ p'] at t2
  linarith

/-! ## Single-minded profiles -/

/-- With voter `i` at `e_c` and all others at `e_d`, the outcome is the mean. -/
theorem outcome_singleMinded (hA : E.Proportional A) (c d : Fin E.numProjects)
    (h0 : (0 : ℝ) ≤ 1 / E.numVoters) (h1 : 1 / (E.numVoters : ℝ) ≤ 1) :
    A (prof E (unitDivision d) i j (unitDivision c) (unitDivision d)) =
      (unitDivision d).mix (unitDivision c) (1 / E.numVoters) h0 h1 := by
  have hn : (E.numVoters : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hprof : ∀ l, prof E (unitDivision d) i j (unitDivision c) (unitDivision d) l =
      if l = i then unitDivision c else unitDivision d := fun l => by simp [prof]
  apply Division.ext
  funext e
  rw [hA _ (fun l => ?_) e]
  · have hsum : ∀ l, (prof E (unitDivision d) i j (unitDivision c) (unitDivision d) l).share e =
        (unitDivision d).share e +
          if l = i then (unitDivision c).share e - (unitDivision d).share e else 0 := fun l => by
      rw [hprof]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun l _ => hsum l, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mem_univ, ite_true, Division.mix]
    field_simp
    ring
  · rw [hprof]
    split_ifs
    · exact ⟨c, rfl⟩
    · exact ⟨d, rfl⟩

theorem unitDivision_ne {m : ℕ} {c d : Fin m} (h : c ≠ d) : unitDivision c ≠ unitDivision d := by
  intro he
  have := congrFun (congrArg Division.share he) c
  simp [unitDivision, h] at this

/-- Among three divisions, two are the ends of a longest side. -/
theorem exists_longest {x y z : Fin E.numProjects} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ o a b : Fin E.numProjects, o ≠ b ∧
      E.disutility (unitDivision o) (unitDivision b) ≤
        E.disutility (unitDivision o) (unitDivision a) ∧
      E.disutility (unitDivision o) (unitDivision a) ≤
        E.disutility (unitDivision a) (unitDivision b) := by
  let d : Fin E.numProjects → Fin E.numProjects → ℝ :=
    fun c e => E.disutility (unitDivision c) (unitDivision e)
  have hd : ∀ c e, d c e = d e c := fun c e => disutility_comm _ _
  change ∃ o a b, o ≠ b ∧ d o b ≤ d o a ∧ d o a ≤ d a b
  have e1 := hd x y
  have e2 := hd x z
  have e3 := hd y z
  rcases le_total (d x y) (d x z) with h1 | h1 <;>
    rcases le_total (d x z) (d y z) with h2 | h2 <;>
    rcases le_total (d x y) (d y z) with h3 | h3
  · exact ⟨x, z, y, hxy, by linarith, by linarith⟩
  · exact ⟨x, z, y, hxy, by linarith, by linarith⟩
  · exact ⟨y, z, x, hxy.symm, by linarith, by linarith⟩
  · exact ⟨y, x, z, hyz, by linarith, by linarith⟩
  · exact ⟨x, y, z, hxz, by linarith, by linarith⟩
  · exact ⟨z, y, x, hxz.symm, by linarith, by linarith⟩
  · exact ⟨z, x, y, hyz.symm, by linarith, by linarith⟩
  · exact ⟨z, x, y, hyz.symm, by linarith, by linarith⟩

/-! ## The solution -/

/-- Three voters and three projects with the sup norm. -/
abbrev supEnvironment : Environment where
  numVoters := 3
  numProjects := 3
  norm := (normSeminorm ℝ (Fin 3 → ℝ)).comp (diffSpace 3).subtype

theorem supEnvironment_valid : supEnvironment.Valid where
  numVoters_pos := three_pos
  numProjects_pos := three_pos
  norm_definite _ hv := Subtype.ext (norm_eq_zero.mp hv)

theorem solution : Stmt_solution := by
  refine ⟨⟨supEnvironment, supEnvironment_valid, le_rfl, le_rfl⟩, ?_⟩
  rintro E hV ⟨hm, hn⟩ A ⟨hS, hP, hA⟩
  obtain ⟨o, a, b, hob, h1, h2⟩ := exists_longest (E := E)
    (x := ⟨0, by omega⟩) (y := ⟨1, by omega⟩) (z := ⟨2, by omega⟩)
    (by simp) (by simp) (by simp)
  have hij : (⟨0, by omega⟩ : Fin E.numVoters) ≠ ⟨1, by omega⟩ := by simp
  have hki : (⟨2, by omega⟩ : Fin E.numVoters) ≠ ⟨0, by omega⟩ := by simp
  have hkj : (⟨2, by omega⟩ : Fin E.numVoters) ≠ ⟨1, by omega⟩ := by simp
  have hn' : (1 : ℝ) ≤ E.numVoters := by
    exact_mod_cast (by omega : 1 ≤ E.numVoters)
  have hw : (0 : ℝ) < 1 / E.numVoters := by positivity
  have hw1 : 1 / (E.numVoters : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hn'
  refine false_of_triangle hV hS hP hij hki hkj (unitDivision_ne hob) h1 h2 hw hw1
    (outcome_singleMinded hA a o _ _) ?_
  rw [prof_swap hij]
  exact outcome_singleMinded hA b o _ _

end LoopGT.BudgetAggregation.EveryNormProportionalProof
