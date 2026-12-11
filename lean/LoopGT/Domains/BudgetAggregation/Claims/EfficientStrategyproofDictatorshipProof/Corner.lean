module

public import LoopGT.Domains.BudgetAggregation.Claims.EfficientStrategyproofDictatorshipProof.Rule

/-!
# No majority rule in dimension at least three

The three steps of the proof that `Rule.lean` describes.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.EfficientStrategyproofDictatorshipProof

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem norm_inv_smul_self' [NormedSpace ℝ V] {x : V} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-! ## Limits of rules -/

/-- Functions that satisfy the conditions of a majority rule in the end, at any given reports,
have a majority rule as a limit, along an ultrafilter. -/
theorem exists_limit (G : ℕ → V → V → V → V)
    (sp₁ : ∀ p q r p', ∀ᶠ n in atTop, ‖p - G n p q r‖ ≤ ‖p - G n p' q r‖)
    (sp₂ : ∀ p q r q', ∀ᶠ n in atTop, ‖q - G n p q r‖ ≤ ‖q - G n p q' r‖)
    (sp₃ : ∀ p q r r', ∀ᶠ n in atTop, ‖r - G n p q r‖ ≤ ‖r - G n p q r'‖)
    (hull : ∀ p q r, ∀ᶠ n in atTop, G n p q r ∈ convexHull ℝ {p, q, r})
    (maj₁₂ : ∀ p q, ∀ᶠ n in atTop, G n p p q = p)
    (maj₁₃ : ∀ p q, ∀ᶠ n in atTop, G n p q p = p)
    (maj₂₃ : ∀ p q, ∀ᶠ n in atTop, G n q p p = p) :
    ∃ g, MajorityRule g ∧
      ∀ p q r, Tendsto (fun n => G n p q r) (hyperfilter ℕ : Filter ℕ) (𝓝 (g p q r)) := by
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hlim : ∀ p q r, ∃ x ∈ convexHull ℝ {p, q, r},
      Tendsto (fun n => G n p q r) (hyperfilter ℕ : Filter ℕ) (𝓝 x) := by
    intro p q r
    have hK : IsCompact (convexHull ℝ {p, q, r}) := (Set.toFinite _).isCompact_convexHull ℝ
    exact hK.ultrafilter_le_nhds' ((hyperfilter ℕ).map fun n => G n p q r) (hU (hull p q r))
  choose g hg hlim using hlim
  have hle : ∀ {a : V} {u w : ℕ → V} {x y : V},
      Tendsto u (hyperfilter ℕ : Filter ℕ) (𝓝 x) → Tendsto w (hyperfilter ℕ : Filter ℕ) (𝓝 y) →
      (∀ᶠ n in atTop, ‖a - u n‖ ≤ ‖a - w n‖) → ‖a - x‖ ≤ ‖a - y‖ := fun hu hw h =>
    le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hu).norm (tendsto_const_nhds.sub hw).norm
      (hU h)
  have heq : ∀ {a : V} {u : ℕ → V} {x : V}, Tendsto u (hyperfilter ℕ : Filter ℕ) (𝓝 x) →
      (∀ᶠ n in atTop, u n = a) → x = a := fun hu h =>
    tendsto_nhds_unique hu (tendsto_const_nhds.congr' (EventuallyEq.symm (hU h)))
  exact ⟨g, ⟨fun p q r p' => hle (hlim _ _ _) (hlim _ _ _) (sp₁ p q r p'),
    fun p q r q' => hle (hlim _ _ _) (hlim _ _ _) (sp₂ p q r q'),
    fun p q r r' => hle (hlim _ _ _) (hlim _ _ _) (sp₃ p q r r'), hg,
    fun p q => heq (hlim _ _ _) (maj₁₂ p q), fun p q => heq (hlim _ _ _) (maj₁₃ p q),
    fun p q => heq (hlim _ _ _) (maj₂₃ p q)⟩, hlim⟩

/-! ## The corner with the smallest angle -/

/-- `c` is the largest cosine of a corner of a majority rule in `V`. -/
def IsMaxCorner (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : ℝ) : Prop :=
  (∃ (g : V → V → V → V) (p q : V), MajorityRule g ∧ ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ g p q 0 = 0 ∧
    inner ℝ p q = c) ∧
  ∀ (g : V → V → V → V) (p q : V), MajorityRule g → ‖p‖ = 1 → ‖q‖ = 1 → g p q 0 = 0 →
    inner ℝ p q ≤ c

theorem exists_max_corner [FiniteDimensional ℝ V] {g : V → V → V → V} (hg : MajorityRule g)
    {e : V} (he : ‖e‖ = 1) : ∃ c, IsMaxCorner V c := by
  let S : Set ℝ := {c | ∃ (g : V → V → V → V) (p q : V), MajorityRule g ∧ ‖p‖ = 1 ∧ ‖q‖ = 1 ∧
    g p q 0 = 0 ∧ inner ℝ p q = c}
  have hne : S.Nonempty := by
    refine ⟨_, fun p q r => g r p q, e, -e, hg.swap₁₂.swap₂₃, he, by rw [norm_neg, he], ?_, rfl⟩
    have h := hg.between e (-e) (t := 1 / 2) (by norm_num) (by norm_num)
    rwa [show e + (1 / 2 : ℝ) • (-e - e) = 0 by module] at h
  have hbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro c ⟨g, p, q, -, hp, hq, -, rfl⟩
    exact (real_inner_le_norm p q).trans (by rw [hp, hq, one_mul])
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hne hbdd
  choose G P Q hG hP hQ h0 hc using huS
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hsphere : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
  obtain ⟨p, hp, hPp⟩ := hsphere.ultrafilter_le_nhds' ((hyperfilter ℕ).map P)
    (Ultrafilter.mem_map.mpr (univ_mem' fun n => by simpa using hP n))
  obtain ⟨q, hq, hQq⟩ := hsphere.ultrafilter_le_nhds' ((hyperfilter ℕ).map Q)
    (Ultrafilter.mem_map.mpr (univ_mem' fun n => by simpa using hQ n))
  replace hPp : Tendsto P (hyperfilter ℕ : Filter ℕ) (𝓝 p) := hPp
  replace hQq : Tendsto Q (hyperfilter ℕ : Filter ℕ) (𝓝 q) := hQq
  rw [mem_sphere_zero_iff_norm] at hp hq
  obtain ⟨g', hg', hlim⟩ := exists_limit G
    (fun p q r p' => .of_forall fun n => (hG n).sp₁ p q r p')
    (fun p q r q' => .of_forall fun n => (hG n).sp₂ p q r q')
    (fun p q r r' => .of_forall fun n => (hG n).sp₃ p q r r')
    (fun p q r => .of_forall fun n => (hG n).hull p q r)
    (fun p q => .of_forall fun n => (hG n).maj₁₂ p q)
    (fun p q => .of_forall fun n => (hG n).maj₁₃ p q)
    (fun p q => .of_forall fun n => (hG n).maj₂₃ p q)
  have hw : ∀ n, ‖G n (P n) q 0‖ ≤ √(2 * ‖q - Q n‖) := by
    intro n
    have h := (hG n).swap₁₂.sq_le_of_near q (Q n) (P n)
    simp only [h0 n, norm_zero, hq, mul_zero, zero_mul, zero_add, mul_one] at h
    exact (le_abs_self _).trans (Real.abs_le_sqrt h)
  have hz : ∀ n, ‖G n p q 0‖ ≤ √(2 * √(2 * ‖q - Q n‖) + 2 * ‖p - P n‖) := by
    intro n
    have h := (hG n).sq_le_of_near p (P n) q
    rw [hP n, hp] at h
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    linarith [hw n]
  have hlim0 : Tendsto (fun n => √(2 * √(2 * ‖q - Q n‖) + 2 * ‖p - P n‖))
      (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖q - Q n‖) (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := q)).sub hQq).norm
    have h2 : Tendsto (fun n => ‖p - P n‖) (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := p)).sub hPp).norm
    simpa using ((((h1.const_mul 2).sqrt).const_mul 2).add (h2.const_mul 2)).sqrt
  have hcorner : g' p q 0 = 0 :=
    tendsto_nhds_unique (hlim p q 0) (squeeze_zero_norm hz hlim0)
  have hinner : inner ℝ p q = sSup S := by
    refine tendsto_nhds_unique (hPp.inner hQq) ?_
    simp only [hc]
    exact hu.mono_left hU
  exact ⟨sSup S, ⟨g', p, q, hg', hp, hq, hcorner, hinner⟩,
    fun g p q hg hp hq h => le_csSup hbdd ⟨g, p, q, hg, hp, hq, h, rfl⟩⟩

/-- Every outcome sees two reports at least at the angle of the smallest corner. -/
theorem IsMaxCorner.inner_le {c : ℝ} (hc : IsMaxCorner V c) {g : V → V → V → V}
    (hg : MajorityRule g) (p q r : V) :
    inner ℝ (p - g p q r) (q - g p q r) ≤ c * (‖p - g p q r‖ * ‖q - g p q r‖) := by
  set x := g p q r with hx
  by_cases hp : p - x = 0
  · simp [hp]
  by_cases hq : q - x = 0
  · simp [hq]
  have hp' : 0 < ‖p - x‖ := norm_pos_iff.mpr hp
  have hq' : 0 < ‖q - x‖ := norm_pos_iff.mpr hq
  have hT := hg.translate x
  have h0 : (fun p q r => g (p + x) (q + x) (r + x) - x) (p - x) (q - x) 0 = 0 := by
    simp only [sub_add_cancel, zero_add]
    rw [hx, hg.self, sub_self]
  have h1 := hT.corner_smul_right (hT.corner_smul h0 (inv_nonneg.mpr hp'.le))
    (inv_nonneg.mpr hq'.le)
  have h := hc.2 _ _ _ hT (norm_inv_smul_self' hp) (norm_inv_smul_self' hq) h1
  rw [inner_smul_left, inner_smul_right] at h
  simp only [conj_trivial] at h
  have h2 := mul_le_mul_of_nonneg_right h (mul_pos hp' hq').le
  refine le_of_eq_of_le ?_ h2
  field_simp

/-- The smallest corner is not straight, if `V` has two orthonormal vectors. -/
theorem IsMaxCorner.neg_one_lt {c : ℝ} (hc : IsMaxCorner V c) {v w : V} (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0) : -1 < c := by
  obtain ⟨g, -, -, hg, -⟩ := hc.1
  by_contra hcon
  push Not at hcon
  set x := g v (-v) w with hx
  have h12 := hc.inner_le hg v (-v) w
  have h13 := hc.inner_le hg.swap₂₃ v w (-v)
  have h23 := hc.inner_le hg.swap₁₂.swap₂₃ (-v) w v
  simp only [← hx] at h12 h13 h23
  set A := ‖v - x‖
  set B := ‖-v - x‖
  set C := ‖w - x‖
  set N := ‖x‖ ^ 2 with hN
  set a := inner ℝ v x with ha
  set b := inner ℝ w x with hb
  have hA : A ^ 2 = 1 - 2 * a + N := by rw [norm_sub_sq_real, hv]; ring
  have hB : B ^ 2 = 1 + 2 * a + N := by
    rw [norm_sub_sq_real, norm_neg, hv, inner_neg_left]; ring
  have hC : C ^ 2 = 1 - 2 * b + N := by rw [norm_sub_sq_real, hw]; ring
  have e12 : inner ℝ (v - x) (-v - x) = N - 1 := by
    simp only [inner_sub_left, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq, hv,
      real_inner_comm v x]
    ring
  have e13 : inner ℝ (v - x) (w - x) = N - a - b := by
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hvw,
      real_inner_comm w x]
    ring
  have e23 : inner ℝ (-v - x) (w - x) = N + a - b := by
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, real_inner_self_eq_norm_sq, hvw,
      real_inner_comm w x]
    ring
  rw [e12] at h12
  rw [e13] at h13
  rw [e23] at h23
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  have hC0 : 0 ≤ C := norm_nonneg _
  have hN0 : 0 ≤ N := sq_nonneg _
  have k12 : A * B ≤ 1 - N := by nlinarith [mul_nonneg hA0 hB0]
  have k13 : A * C ≤ a + b - N := by nlinarith [mul_nonneg hA0 hC0]
  have k23 : B * C ≤ b - a - N := by nlinarith [mul_nonneg hB0 hC0]
  have hNa : N ≤ a ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hA0 hB0) k12 2
    rw [mul_pow, hA, hB] at h
    nlinarith
  have hbessel : a ^ 2 + b ^ 2 ≤ N := by
    have h : 0 ≤ ‖x - (a • v + b • w)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_right, hvw, norm_smul, norm_smul, hv, hw, real_inner_comm v x,
      real_inner_comm w x, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs] at h
    linarith
  have hb0 : b = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm (by linarith) (sq_nonneg b))
  have hNz : N = 0 := by linarith [mul_nonneg hA0 hC0, mul_nonneg hB0 hC0]
  have ha0 : a = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm (by linarith [sq_nonneg b]) (sq_nonneg a))
  have hAC : A * C ≤ 0 := by linarith
  have hA1 : A ^ 2 = 1 := by linarith
  have hC1 : C ^ 2 = 1 := by linarith
  have h := mul_pow A C 2
  rw [le_antisymm hAC (mul_nonneg hA0 hC0), hA1, hC1] at h
  norm_num at h

/-! ## A corner with a right angle -/

theorem exists_right_corner [FiniteDimensional ℝ V] {g : V → V → V → V} (hg : MajorityRule g)
    {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0) :
    ∃ (g : V → V → V → V) (p u : V), MajorityRule g ∧ p ≠ 0 ∧ u ≠ 0 ∧ inner ℝ p u = 0 ∧
      g p u 0 = 0 := by
  obtain ⟨c, hc⟩ := exists_max_corner hg hv
  have hc1 := hc.neg_one_lt hv hw hvw
  obtain ⟨g, p, q, hg, hp, hq, h0, hpq⟩ := hc.1
  have hc0 : c ≤ 0 := by
    have h := hg.inner_le_zero p q 0
    rw [h0, sub_zero, sub_zero, hpq] at h
    exact h
  -- `u` is orthogonal to `p`, on the side away from `q`.
  set u := c • p - q with hu
  have hpu : inner ℝ p u = 0 := by
    rw [hu, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hp, hpq]
    ring
  have hqu : q = c • p - u := by rw [hu]; abel
  have huu : ‖u‖ ^ 2 = 1 - c ^ 2 := by
    rw [hu, norm_sub_sq_real, norm_smul, inner_smul_left, hp, hq, hpq, mul_one,
      Real.norm_eq_abs, sq_abs]
    simp only [conj_trivial]
    ring
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at huu
    nlinarith
  refine ⟨fun p q r => g p r q, p, u, hg.swap₂₃, norm_ne_zero_iff.mp (by rw [hp]; norm_num), hu0,
    hpu, ?_⟩
  change g p 0 u = 0
  have hu1 : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
  have key : ∀ t : ℝ, 2 ≤ t → ‖g p 0 u‖ ^ 2 ≤ 16 / t := by
    intro t ht
    set y := g p (t • q) u with hy
    have hz : ‖g p 0 u‖ ≤ ‖y‖ := by
      have h := hg.sp₂ p 0 u (t • q)
      rwa [zero_sub, zero_sub, norm_neg, norm_neg] at h
    have h1 : ‖y‖ ^ 2 ≤ 2 * inner ℝ u y := by
      have h := sq_sub_le_of_norm_le (hg.sp₃ p (t • q) u 0)
      rw [hg.corner_smul_right h0 (by linarith : (0 : ℝ) ≤ t), norm_zero, inner_zero_right] at h
      linarith
    have h2 : inner ℝ u y ≤ ‖u‖ * ‖y‖ := real_inner_le_norm _ _
    have hy2 : ‖y‖ ≤ 2 := by
      by_contra hcon
      push Not at hcon
      nlinarith [norm_nonneg y]
    have h3 := hc.inner_le hg p (t • q) u
    rw [← hy] at h3
    set a := inner ℝ p y with ha
    set b := inner ℝ u y with hb
    have hqy : inner ℝ q y = c * a - b := by
      rw [hqu, inner_sub_left, inner_smul_left]
      rfl
    have e3 : inner ℝ (p - y) (t • q - y) = t * c - a - t * (c * a - b) + ‖y‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        hpq, real_inner_self_eq_norm_sq, real_inner_comm q y, hqy]
      ring
    rw [e3] at h3
    have ha1 : |a| ≤ ‖y‖ := by
      have h := abs_real_inner_le_norm p y
      rwa [hp, one_mul] at h
    have hd1 : 1 - a ≤ ‖p - y‖ := by
      have h := real_inner_le_norm p (p - y)
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hp] at h
      linarith
    have hd2 : ‖p - y‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [hp]; linarith)
    have hd3 : t - 2 ≤ ‖t • q - y‖ := by
      have h := norm_sub_norm_le (t • q) y
      rw [norm_smul, hq, mul_one, Real.norm_of_nonneg (by linarith)] at h
      linarith
    have h4 : (1 - a) * t - 6 ≤ ‖p - y‖ * ‖t • q - y‖ := by
      have h5 := mul_le_mul_of_nonneg_left hd3 (norm_nonneg (p - y))
      nlinarith
    have h5 : c * (‖p - y‖ * ‖t • q - y‖) ≤ c * ((1 - a) * t - 6) :=
      mul_le_mul_of_nonpos_left h4 hc0
    have h6 : t * b ≤ 8 := by
      have := (abs_le.mp ha1).2
      nlinarith [sq_nonneg ‖y‖]
    rw [le_div_iff₀ (by linarith)]
    have h7 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    nlinarith
  apply eq_zero_of_sq_le
  by_contra hcon
  push Not at hcon
  have h := key (max 2 (32 / ‖g p 0 u‖ ^ 2)) (le_max_left _ _)
  rw [le_div_iff₀ (by positivity)] at h
  have h2 := mul_le_mul_of_nonneg_left (le_max_right 2 (32 / ‖g p 0 u‖ ^ 2)) hcon.le
  rw [mul_div_cancel₀ _ hcon.ne'] at h2
  linarith

/-! ## All right corners -/

namespace MajorityRule

variable {g : V → V → V → V}

theorem corner_zero_left (hg : MajorityRule g) (q : V) : g 0 q 0 = 0 := hg.maj₁₃ 0 q

/-- An outcome has no component along the second vector of a corner, if the first vector is the
first report and the third report is `0`. -/
theorem inner_le_of_corner (hg : MajorityRule g) {v w : V} (h : g v w 0 = 0) (q : V) :
    inner ℝ w (g v q 0) ≤ 0 := by
  set y := g v q 0
  have key : ∀ t : ℝ, 0 ≤ t → 2 * t * inner ℝ w y ≤ ‖y‖ ^ 2 := by
    intro t ht
    have h1 := sq_sub_le_of_norm_le (hg.sp₂ v (t • w) 0 q)
    rw [hg.corner_smul_right h ht, norm_zero, inner_zero_right, inner_smul_left] at h1
    simp only [conj_trivial] at h1
    change _ ≤ ‖y‖ ^ 2 - 2 * (t * inner ℝ w y) at h1
    linarith
  by_contra hcon
  push Not at hcon
  have h1 := key (‖y‖ ^ 2 / inner ℝ w y + 1) (by positivity)
  have h2 : ‖y‖ ^ 2 / inner ℝ w y * inner ℝ w y = ‖y‖ ^ 2 := by field_simp
  nlinarith [sq_nonneg ‖y‖]

/-- The second vector of a right corner can be turned by less than a right angle. -/
theorem corner_turn (hg : MajorityRule g) {v w w' : V} (h : g v w 0 = 0) (hw : inner ℝ w v = 0)
    (hw' : inner ℝ w' v = 0) (hww' : 0 < inner ℝ w w') : g v w' 0 = 0 := by
  have h1 := hg.inner_le_of_corner h w'
  obtain ⟨a, b, c, ha, hb, hc, -, hy⟩ := exists_coeff (hg.hull v w' 0)
  have hb0 : b = 0 := by
    rw [hy, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hw, inner_zero_right] at h1
    nlinarith
  have h2 := sq_sub_le_of_norm_le (hg.sp₂ v w' 0 0)
  rw [hg.maj₂₃, norm_zero, inner_zero_right] at h2
  have h3 : inner ℝ w' (g v w' 0) = 0 := by
    rw [hy, hb0, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hw', inner_zero_right]
    ring
  apply eq_zero_of_sq_le
  linarith

/-- The second vector of a right corner can be turned by a right angle. -/
theorem corner_turn_right (hg : MajorityRule g) {v w n : V} (h : g v w 0 = 0) (hw0 : w ≠ 0)
    (hw : inner ℝ w v = 0) (hn : inner ℝ n v = 0) (hwn : inner ℝ w n = 0) : g v n 0 = 0 := by
  by_cases hn0 : n = 0
  · rw [hn0]
    exact hg.maj₂₃ 0 v
  have h1 : g v (w + n) 0 = 0 := by
    refine hg.corner_turn h hw (by rw [inner_add_left, hw, hn, add_zero]) ?_
    rw [inner_add_right, hwn, add_zero]
    exact real_inner_self_pos.mpr hw0
  refine hg.corner_turn h1 (by rw [inner_add_left, hw, hn, add_zero]) hn ?_
  rw [inner_add_left, hwn, zero_add]
  exact real_inner_self_pos.mpr hn0

theorem exists_orthogonal [FiniteDimensional ℝ V] (hV : 3 ≤ Module.finrank ℝ V) (a b : V) :
    ∃ n : V, n ≠ 0 ∧ inner ℝ n a = 0 ∧ inner ℝ n b = 0 := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ {a, b}) ≤ 2 := by
    classical
    have h := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset V)
    rw [Finset.coe_pair] at h
    exact h.trans Finset.card_le_two
  have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {a, b})
  have h3 : (Submodule.span ℝ {a, b})ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  rw [Submodule.mem_orthogonal'] at hn
  exact ⟨n, hn0, hn a (Submodule.subset_span (by simp)), hn b (Submodule.subset_span (by simp))⟩

/-- The second vector of a right corner can be any vector orthogonal to the first. -/
theorem corner_any [FiniteDimensional ℝ V] (hV : 3 ≤ Module.finrank ℝ V) (hg : MajorityRule g)
    {v w w' : V} (h : g v w 0 = 0) (hw0 : w ≠ 0) (hw : inner ℝ w v = 0)
    (hw' : inner ℝ w' v = 0) : g v w' 0 = 0 := by
  obtain ⟨n, hn0, hnv, hnw⟩ := exists_orthogonal hV v w
  have hwn : inner ℝ w n = 0 := by rw [real_inner_comm, hnw]
  have h1 := hg.corner_turn_right h hw0 hw hnv hwn
  have hnv' : inner ℝ (-n) v = 0 := by rw [inner_neg_left, hnv, neg_zero]
  have h2 := hg.corner_turn_right h hw0 hw hnv' (by rw [inner_neg_right, hwn, neg_zero])
  rcases lt_trichotomy (inner ℝ n w') 0 with h3 | h3 | h3
  · exact hg.corner_turn h2 hnv' hw' (by rw [inner_neg_left]; linarith)
  · exact hg.corner_turn_right h1 hn0 hnv hw' h3
  · exact hg.corner_turn h1 hnv hw' h3

/-- If a rule has one right corner, all pairs of orthogonal vectors are corners. -/
theorem all_corners [FiniteDimensional ℝ V] (hV : 3 ≤ Module.finrank ℝ V) (hg : MajorityRule g)
    {v w : V} (h : g v w 0 = 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : inner ℝ v w = 0) {p q : V}
    (hpq : inner ℝ p q = 0) : g p q 0 = 0 := by
  obtain ⟨u, hu0, huv, hup⟩ := exists_orthogonal hV v p
  have h1 : g v u 0 = 0 := hg.corner_any hV h hw0 (by rw [real_inner_comm, hvw]) huv
  have h2 : g p u 0 = 0 :=
    hg.swap₁₂.corner_any hV h1 hv0 (by rw [real_inner_comm, huv])
      (by rw [real_inner_comm, hup])
  exact hg.corner_any hV h2 hu0 hup (by rw [real_inner_comm, hpq])

/-! ## The contradiction -/

/-- If orthogonal vectors are corners, the outcome at the vertices of an equilateral triangle
`p`, `q`, `0` is the midpoint of `p` and `0`. -/
theorem eq_midpoint (hg : MajorityRule g) (hall : ∀ p q, inner ℝ p q = 0 → g p q 0 = 0) {p q : V}
    (hpq : ‖p‖ ^ 2 = 2 * inner ℝ p q) : g p q 0 = (1 / 2 : ℝ) • p := by
  set w := q - (1 / 2 : ℝ) • p with hw
  have hpw : inner ℝ p w = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hpq]
    ring
  have hwp : inner ℝ w p = 0 := by rw [real_inner_comm, hpw]
  have h1 := hg.inner_le_of_corner (hall p w hpw) q
  obtain ⟨a, b, c, ha, hb, hc, -, hy⟩ := exists_coeff (hg.hull p q 0)
  have hy' : g p q 0 = (a + b / 2) • p + b • w := by
    rw [hy, hw]
    module
  have hbw : b • w = 0 := by
    rw [hy', inner_add_right, inner_smul_right, inner_smul_right, hwp,
      real_inner_self_eq_norm_sq] at h1
    by_cases hw0 : w = 0
    · rw [hw0, smul_zero]
    · have h2 : 0 < ‖w‖ ^ 2 := by positivity
      have h3 : b = 0 := by nlinarith
      rw [h3, zero_smul]
  rw [hbw, add_zero] at hy'
  have h2 : g p ((1 / 2 : ℝ) • p) 0 = (1 / 2 : ℝ) • p := by
    have h := hg.swap₁₂.between p 0 (t := 1 / 2) (by norm_num) (by norm_num)
    rwa [show p + (1 / 2 : ℝ) • (0 - p) = (1 / 2 : ℝ) • p by module] at h
  have h3 := hg.sp₂ p q 0 ((1 / 2 : ℝ) • p)
  rw [h2, hy'] at h3
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [show q - (a + b / 2) • p = w + (1 / 2 - (a + b / 2)) • p by rw [hw]; module, ← hw,
    norm_add_sq_real, inner_smul_right, hwp] at h4
  have h5 : (1 / 2 - (a + b / 2)) • p = 0 := eq_zero_of_sq_le (by linarith)
  rw [hy', ← sub_eq_zero, ← neg_eq_zero, neg_sub, ← sub_smul, h5]

end MajorityRule

/-- In dimension at least three there is no majority rule. -/
theorem MajorityRule.false [FiniteDimensional ℝ V] (hV : 3 ≤ Module.finrank ℝ V)
    {g : V → V → V → V} (hg : MajorityRule g) : False := by
  obtain ⟨a, ha0, -⟩ := exists_orthogonal hV (0 : V) 0
  obtain ⟨b, hb0, hba, -⟩ := exists_orthogonal hV a a
  obtain ⟨c, hc0, hca, hcb⟩ := exists_orthogonal hV a b
  have hunit : ∀ x : V, x ≠ 0 → ‖‖x‖⁻¹ • x‖ = 1 := fun x hx => norm_inv_smul_self' hx
  have horth : ∀ x y : V, inner ℝ x y = 0 → inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) = 0 := by
    intro x y h
    rw [inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]
  have ha := hunit a ha0
  have hb := hunit b hb0
  have hc := hunit c hc0
  have hba' := horth b a hba
  have hca' := horth c a hca
  have hcb' := horth c b hcb
  generalize ‖a‖⁻¹ • a = e₁ at *
  generalize ‖b‖⁻¹ • b = e₂ at *
  generalize ‖c‖⁻¹ • c = e₃ at *
  obtain ⟨g, v, w, hg, hv0, hw0, hvw, h⟩ := exists_right_corner hg hb ha hba'
  have hall : ∀ p q, inner ℝ p q = 0 → g p q 0 = 0 := fun p q hpq =>
    hg.all_corners hV h hv0 hw0 hvw hpq
  have hN : ∀ {x y : V}, ‖x‖ = 1 → ‖y‖ = 1 → inner ℝ x y = 0 → ‖y + x‖ ^ 2 = 2 := by
    intro x y hx hy hxy
    rw [norm_add_sq_real, hx, hy, real_inner_comm, hxy]
    norm_num
  have hpq : inner ℝ (e₁ + e₂) (e₁ + e₃) = 1 := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, ha, hba',
      real_inner_comm e₃ e₁, hca', real_inner_comm e₃ e₂, hcb']
    norm_num
  have h1 := hg.eq_midpoint hall (p := e₁ + e₂) (q := e₁ + e₃)
    (by rw [hN hb ha hba', hpq]; norm_num)
  have h2 := hg.swap₁₂.eq_midpoint (fun p q hpq => hall q p (by rw [real_inner_comm, hpq]))
    (p := e₁ + e₃) (q := e₁ + e₂) (by rw [hN hc ha hca', real_inner_comm, hpq]; norm_num)
  have h3 : e₂ = e₃ := by
    have h4 := h1.symm.trans h2
    have h5 : (2 : ℝ) • (1 / 2 : ℝ) • (e₁ + e₂) = (2 : ℝ) • (1 / 2 : ℝ) • (e₁ + e₃) := by rw [h4]
    simpa [smul_smul] using h5
  rw [h3, real_inner_self_eq_norm_sq, hc] at hcb'
  norm_num at hcb'

end LoopGT.BudgetAggregation.EfficientStrategyproofDictatorshipProof
