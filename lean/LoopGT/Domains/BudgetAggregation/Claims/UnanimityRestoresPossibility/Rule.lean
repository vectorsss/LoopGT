module

public import LoopGT.Domains.BudgetAggregation.Claims.UnanimityRestoresPossibility
public import LoopGT.Domains.BudgetAggregation.Lemmas.Lp

/-!
# Claim `unanimity_restores_possibility`: the rule

The mechanisms of the claim are of one kind. There is a default division and there are some axes.
Along each axis, the outcome is the point nearest to the default in the interval that the reports
span: it leaves the default only as far as every voter wants it to (`IsClip`). Such a mechanism is
anonymous and unanimous, and it is strategy-proof if the norm is monotone along the axes
(`Axes.exists_rule`). `Axes.exists_fairRule` gives the conditions under which the outcome is always a
division and the mechanism is sign proportional.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation.UnanimityRestoresPossibility

open Environment

/-! ## One axis -/

/-- The number `b` is between `a` and `c`. -/
def Btw (a b c : ℝ) : Prop :=
  (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)

/-- The number `c` is the point of the interval that the numbers `x i` span that is nearest to
`z`. -/
def IsClip {n : ℕ} (z : ℝ) (x : Fin n → ℝ) (c : ℝ) : Prop :=
  ((z ≤ c ∨ ∀ i, x i ≤ c) ∧ ∃ i, x i ≤ c) ∧ ((c ≤ z ∨ ∀ i, c ≤ x i) ∧ ∃ i, c ≤ x i)

theorem exists_isClip {n : ℕ} (hn : 0 < n) (z : ℝ) (x : Fin n → ℝ) : ∃ c, IsClip z x c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨l, hl⟩ := Finite.exists_min x
  obtain ⟨h, hh⟩ := Finite.exists_max x
  have hlh := hl h
  rcases le_total z (x l) with h1 | h1
  · exact ⟨x l, ⟨Or.inl h1, l, le_rfl⟩, Or.inr hl, l, le_rfl⟩
  · rcases le_total z (x h) with h2 | h2
    · exact ⟨z, ⟨Or.inl le_rfl, l, h1⟩, Or.inl le_rfl, h, h2⟩
    · exact ⟨x h, ⟨Or.inr hh, h, le_rfl⟩, Or.inl h2, h, le_rfl⟩

theorem IsClip.unique {n : ℕ} {z : ℝ} {x : Fin n → ℝ} {c c' : ℝ} (hc : IsClip z x c)
    (hc' : IsClip z x c') : c = c' := by
  have key : ∀ {a b : ℝ}, IsClip z x a → IsClip z x b → a ≤ b := by
    intro a b ha hb
    obtain ⟨-, ha1, k, hk⟩ := ha
    obtain ⟨⟨hb1, l, hl⟩, -⟩ := hb
    rcases ha1 with ha1 | ha1
    · rcases hb1 with hb1 | hb1
      · exact ha1.trans hb1
      · exact hk.trans (hb1 k)
    · exact (ha1 l).trans hl
  exact le_antisymm (key hc hc') (key hc' hc)

theorem IsClip.const {n : ℕ} {z a c : ℝ} (hc : IsClip z (fun _ : Fin n => a) c) : c = a := by
  obtain ⟨⟨-, _, h1⟩, -, _, h2⟩ := hc
  exact le_antisymm h2 h1

theorem IsClip.perm {n : ℕ} {z c : ℝ} {x : Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    (hc : IsClip z x c) : IsClip z (fun i => x (σ i)) c := by
  obtain ⟨⟨h1, k, hk⟩, h2, l, hl⟩ := hc
  exact ⟨⟨h1.imp_right fun h i => h (σ i), σ.symm k, by simpa using hk⟩,
    h2.imp_right fun h i => h (σ i), σ.symm l, by simpa using hl⟩

/-- A voter who changes her report moves the outcome no closer to her. -/
theorem IsClip.between {n : ℕ} {z c c' : ℝ} {x y : Fin n → ℝ} (i : Fin n)
    (hxy : ∀ k, k ≠ i → y k = x k) (hc : IsClip z x c) (hc' : IsClip z y c') :
    Btw (x i) c c' := by
  rcases lt_trichotomy (x i) c with h | h | h
  · refine Or.inl ⟨h.le, ?_⟩
    obtain ⟨-, h1, k, hk⟩ := hc
    have hz : c ≤ z := h1.resolve_right fun h' => absurd (h' i) (not_le.mpr h)
    have hki : k ≠ i := by
      rintro rfl
      exact absurd hk (not_le.mpr h)
    rcases hc'.1.1 with h2 | h2
    · exact hz.trans h2
    · exact hk.trans (hxy k hki ▸ h2 k)
  · rcases le_total c c' with h' | h'
    · exact Or.inl ⟨h.le, h'⟩
    · exact Or.inr ⟨h', h.ge⟩
  · refine Or.inr ⟨?_, h.le⟩
    obtain ⟨⟨h1, k, hk⟩, -⟩ := hc
    have hz : z ≤ c := h1.resolve_right fun h' => absurd (h' i) (not_le.mpr h)
    have hki : k ≠ i := by
      rintro rfl
      exact absurd hk (not_le.mpr h)
    rcases hc'.2.1 with h2 | h2
    · exact h2.trans hz
    · exact (hxy k hki ▸ h2 k).trans hk

/-- In either direction, the default is no farther out than the outcome or all reports are not. -/
theorem IsClip.default_or {n : ℕ} {z c : ℝ} {x : Fin n → ℝ} (hc : IsClip z x c) (a : ℝ) :
    a * z ≤ a * c ∨ ∀ i, a * x i ≤ a * c := by
  rcases le_total 0 a with ha | ha
  · exact hc.1.1.imp (fun h => mul_le_mul_of_nonneg_left h ha)
      fun h i => mul_le_mul_of_nonneg_left (h i) ha
  · exact hc.2.1.imp (fun h => mul_le_mul_of_nonpos_left h ha)
      fun h i => mul_le_mul_of_nonpos_left (h i) ha

theorem IsClip.exists_le {n : ℕ} {z c : ℝ} {x : Fin n → ℝ} (hc : IsClip z x c) (a : ℝ) :
    ∃ i, a * x i ≤ a * c := by
  rcases le_total 0 a with ha | ha
  · exact hc.1.2.imp fun i h => mul_le_mul_of_nonneg_left h ha
  · exact hc.2.2.imp fun i h => mul_le_mul_of_nonpos_left h ha

/-- If the default and one report are strictly on the same side of `a`, the outcome is not `a`. -/
theorem IsClip.ne {n : ℕ} {z c a : ℝ} {x : Fin n → ℝ} (hc : IsClip z x c) (i : Fin n)
    (h : 0 < (x i - a) * (z - a)) : c ≠ a := by
  rintro rfl
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hc.1.1 with h3 | h3
    · linarith
    · linarith [h3 i]
  · rcases hc.2.1 with h3 | h3
    · linarith
    · linarith [h3 i]

/-! ## The mechanism -/

/-- Axes for an environment: coordinates of the divisions along which the norm is monotone. -/
structure Axes (E : Environment) (d : ℕ) where
  /-- The coordinates of a division. -/
  coord : Division E.numProjects → Fin d → ℝ
  /-- A division is determined by its coordinates. -/
  inj : ∀ p q, coord p = coord q → p = q
  /-- The disutility does not decrease if every coordinate of the outcome moves away. -/
  mono : ∀ p q q', (∀ j, Btw (coord p j) (coord q j) (coord q' j)) →
    E.disutility p q ≤ E.disutility p q'

theorem Axes.exists_rule {E : Environment} {d : ℕ} (X : Axes E d) (hn : 0 < E.numVoters)
    (z : Fin d → ℝ)
    (hreal : ∀ (P : E.Profile) (g : Fin d → ℝ),
      (∀ j, IsClip (z j) (fun i => X.coord (P i) j) (g j)) → ∃ q, X.coord q = g) :
    ∃ A : E.Mechanism, IsUnanimousRule E A ∧
      ∀ P j, IsClip (z j) (fun i => X.coord (P i) j) (X.coord (A P) j) := by
  have h : ∀ P : E.Profile, ∃ q, ∀ j, IsClip (z j) (fun i => X.coord (P i) j) (X.coord q j) := by
    intro P
    choose g hg using fun j => exists_isClip hn (z j) (fun i => X.coord (P i) j)
    obtain ⟨q, hq⟩ := hreal P g hg
    exact ⟨q, fun j => hq ▸ hg j⟩
  choose A hA using h
  refine ⟨A, ⟨?_, ?_, ?_⟩, hA⟩
  · intro P i r
    refine X.mono _ _ _ fun j => ?_
    refine IsClip.between (x := fun k => X.coord (P k) j) i (fun k hk => ?_) (hA P j)
      (hA (Function.update P i r) j)
    simp only [Function.update_of_ne hk]
  · intro p
    exact X.inj _ _ (funext fun j => (hA (fun _ => p) j).const)
  · intro P σ
    refine X.inj _ _ (funext fun j => ?_)
    exact (hA (fun i => P (σ i)) j).unique ((hA P j).perm σ)

/-- A sign proportional mechanism satisfies single-minded positive share, for every norm. -/
theorem positiveShare {E : Environment} (hE : E.Valid) (hm : 2 ≤ E.numProjects) {A : E.Mechanism}
    (hA : E.SignProportional A) : E.SingleMindedPositiveShare A := by
  intro P hP i
  obtain ⟨k, hk⟩ := hP i
  have hsum : 0 < ∑ i, (P i).share k := by
    refine Finset.sum_pos' (fun i _ => (P i).share_nonneg k) ⟨i, Finset.mem_univ i, ?_⟩
    rw [hk]
    simp [unitDivision]
  have hpos := hA P hP k hsum
  rw [hk]
  generalize A P = q at hpos
  set s := q.share k with hs
  have hs1 : s ≤ 1 := by
    rw [hs, ← q.sum_share]
    exact Finset.single_le_sum (fun j _ => q.share_nonneg j) (Finset.mem_univ k)
  by_cases hq : q = unitDivision k
  · have : Nontrivial (Fin E.numProjects) := Fin.nontrivial_iff_two_le.mpr hm
    obtain ⟨l, hl⟩ := exists_ne k
    refine ⟨unitDivision l, ?_⟩
    rw [hq, disutility_self]
    refine hE.disutility_pos fun h => ?_
    have := congrFun (congrArg Division.share h) k
    simp [unitDivision, hl.symm] at this
  · have hs2 : s < 1 := by
      refine hs1.lt_of_ne fun h1 => hq ?_
      have h0 : ∑ j ∈ Finset.univ.erase k, q.share j = 0 := by
        have := Finset.add_sum_erase Finset.univ q.share (Finset.mem_univ k)
        rw [q.sum_share, ← hs, h1] at this
        linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => q.share_nonneg j] at h0
      ext j
      by_cases hj : j = k
      · subst hj
        simp [unitDivision, ← hs, h1]
      · simp [unitDivision, hj, h0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
    have hd : 0 < 1 - s := by linarith
    -- The division `q` without the share of the project `k`.
    let r : Division E.numProjects :=
      { share := fun j => (q.share j - s * (unitDivision k).share j) / (1 - s)
        share_nonneg := fun j => by
          refine div_nonneg ?_ hd.le
          by_cases hj : j = k
          · subst hj
            simp [unitDivision, hs]
          · simp [unitDivision, hj, q.share_nonneg j]
        sum_share := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, q.sum_share,
            (unitDivision k).sum_share, mul_one, div_self hd.ne'] }
    have hr : q = (unitDivision k).mix r (1 - s) hd.le (by linarith) := by
      ext j
      simp only [Division.mix, r]
      field_simp
      ring
    have hne : unitDivision k ≠ r := by
      intro h
      apply hq
      rw [hr, ← h]
      ext j
      simp only [Division.mix]
      ring
    refine ⟨r, ?_⟩
    rw [hr, disutility_mix_left]
    have := hE.disutility_pos hne
    nlinarith

/-- A sufficient condition for a fair rule. The shares are affine functions of the coordinates, and
each depends on at most two of them. The default `z` has positive shares, and it is in a general
position to the unit divisions. -/
theorem Axes.exists_fairRule {E : Environment} {d : ℕ} (X : Axes E d) (hE : E.Valid)
    (hm : 2 ≤ E.numProjects) (z : Division E.numProjects) (c : Fin E.numProjects → ℝ)
    (b : Fin E.numProjects → Fin d → ℝ)
    (hshare : ∀ p k, p.share k = c k + ∑ j, b k j * X.coord p j)
    (hreal : ∀ g : Fin d → ℝ, (∀ k, 0 ≤ c k + ∑ j, b k j * g j) → ∃ q, X.coord q = g)
    (htwo : ∀ k, ∃ j₁ j₂, ∀ j, b k j ≠ 0 → j = j₁ ∨ j = j₂)
    (hz : ∀ k, 0 < z.share k)
    (hgood : ∀ k l, k ≠ l → ∃ j, b k j ≠ 0 ∧
      0 < (X.coord (unitDivision k) j - X.coord (unitDivision l) j) *
        (X.coord z j - X.coord (unitDivision l) j)) :
    ∃ A : E.Mechanism, IsFairRule E A := by
  -- Every share of the outcome is at least that of the default or of a report, term by term.
  have key : ∀ (P : E.Profile) (g : Fin d → ℝ),
      (∀ j, IsClip (X.coord z j) (fun i => X.coord (P i) j) (g j)) → ∀ k,
        (∀ j, b k j * X.coord z j ≤ b k j * g j) ∨
          ∃ i, ∀ j, b k j * X.coord (P i) j ≤ b k j * g j := by
    intro P g hg k
    obtain ⟨j₁, j₂, h12⟩ := htwo k
    have hext : ∀ f : Fin d → ℝ, b k j₁ * f j₁ ≤ b k j₁ * g j₁ → b k j₂ * f j₂ ≤ b k j₂ * g j₂ →
        ∀ j, b k j * f j ≤ b k j * g j := by
      intro f h1 h2 j
      by_cases hj : b k j = 0
      · simp [hj]
      · rcases h12 j hj with rfl | rfl
        · exact h1
        · exact h2
    rcases (hg j₁).default_or (b k j₁) with h1 | h1
    · rcases (hg j₂).default_or (b k j₂) with h2 | h2
      · exact Or.inl (hext _ h1 h2)
      · obtain ⟨i, hi⟩ := (hg j₁).exists_le (b k j₁)
        exact Or.inr ⟨i, hext _ hi (h2 i)⟩
    · obtain ⟨i, hi⟩ := (hg j₂).exists_le (b k j₂)
      exact Or.inr ⟨i, hext _ (h1 i) hi⟩
  have hle : ∀ (g : Fin d → ℝ) (p : Division E.numProjects) k,
      (∀ j, b k j * X.coord p j ≤ b k j * g j) → p.share k ≤ c k + ∑ j, b k j * g j := by
    intro g p k h
    rw [hshare]
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h j
    linarith
  obtain ⟨A, hA, hclip⟩ := X.exists_rule hE.numVoters_pos (X.coord z) fun P g hg => by
    refine hreal g fun k => ?_
    rcases key P g hg k with h | ⟨i, h⟩
    · exact (z.share_nonneg k).trans (hle g z k h)
    · exact ((P i).share_nonneg k).trans (hle g (P i) k h)
  have hsign : E.SignProportional A := by
    intro P hP k hk
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk.ne'
    have hi₀' : P i₀ = unitDivision k := by
      obtain ⟨l, hl⟩ := hP i₀
      rw [hl] at hi₀ ⊢
      by_cases hkl : k = l
      · rw [hkl]
      · exact absurd (by simp [unitDivision, hkl]) hi₀
    rw [hshare]
    rcases key P _ (hclip P) k with h | ⟨i, h⟩
    · exact (hz k).trans_le (hle _ z k h)
    · obtain ⟨l, hl⟩ := hP i
      by_cases hkl : k = l
      · refine lt_of_lt_of_le ?_ (hle _ (P i) k h)
        rw [hl, hkl]
        simp [unitDivision]
      · refine ((P i).share_nonneg k).trans_lt ?_
        rw [hshare]
        refine add_lt_add_right (Finset.sum_lt_sum (fun j _ => h j) ?_) _
        obtain ⟨j, hj, hpos⟩ := hgood k l hkl
        refine ⟨j, Finset.mem_univ j, (h j).lt_of_ne fun heq => ?_⟩
        have hne := (hclip P j).ne (a := X.coord (unitDivision l) j) i₀ (by rw [hi₀']; exact hpos)
        rw [hl] at heq
        exact hne (mul_left_cancel₀ hj heq).symm
  exact ⟨A, hA, hsign, positiveShare hE hm hsign⟩

end LoopGT.BudgetAggregation.UnanimityRestoresPossibility
