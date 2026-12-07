module

public import LoopGT.Domains.AffineCongestion.Claims.MaxCostSeriesParallelSymmetricUpper2

/-!
# Solution `max_cost_series_parallel_symmetric_upper_2`: a flow lemma on series-parallel networks

Let a finite family of `(s, t)`-paths `π i`, `i ∈ s`, of a series-parallel network carry real
coefficients `c i`, of any sign. They define the edge values `x_e = ∑_{i ∈ s, e ∈ π i} c i` and the
value `V = ∑_{i ∈ s} c i`. For nonnegative edge weights `w`, some path `q` of the network satisfies
`max 0 V * w(q) ≤ ∑_e max 0 x_e * w_e` (`exists_path_le`).

This is where the structure of the network enters: every `(s, t)`-path of a series-parallel network
crosses each of its minimal cuts exactly once, so the positive part of `x` carries a flow of value
at least `V`, and the cheapest path costs at most its average. The proof is a plain induction on
`IsSeriesParallelPaths`: in series the two parts carry the same value and their bounds add up; in
parallel the values add up, `max 0 (V₁ + V₂) ≤ max 0 V₁ + max 0 V₂`, and the cheaper of the two
paths serves both.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricUpper2

open Finset
open LoopGT.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric

variable {α : Type} [DecidableEq α]

/-- Every path of a series-parallel network is a subset of its edge set. -/
theorem subset_of_mem_paths {E : Finset α} {paths : Finset (Finset α)}
    (h : IsSeriesParallelPaths E paths) : ∀ p ∈ paths, p ⊆ E := by
  induction h with
  | edge e =>
    intro p hp
    rw [Finset.mem_singleton.mp hp]
  | series _ _ _ ih₁ ih₂ =>
    intro p hp
    obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := Finset.mem_image₂.mp hp
    exact Finset.union_subset_union (ih₁ p₁ hp₁) (ih₂ p₂ hp₂)
  | parallel _ _ _ ih₁ ih₂ =>
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (ih₁ p hp).trans Finset.subset_union_left
    · exact (ih₂ p hp).trans Finset.subset_union_right

/-- In a series composition, a path `p₁ ∪ p₂` meets the edge set of the first part in `p₁`. -/
theorem union_inter_left {E₁ E₂ p₁ p₂ : Finset α} (hd : Disjoint E₁ E₂) (h₁ : p₁ ⊆ E₁)
    (h₂ : p₂ ⊆ E₂) : (p₁ ∪ p₂) ∩ E₁ = p₁ := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hx | hx, hx₁⟩
    · exact hx
    · exact absurd (h₂ hx) (Finset.disjoint_left.mp hd hx₁)
  · intro hx
    exact ⟨Or.inl hx, h₁ hx⟩

/-- In a series composition, a path `p₁ ∪ p₂` meets the edge set of the second part in `p₂`. -/
theorem union_inter_right {E₁ E₂ p₁ p₂ : Finset α} (hd : Disjoint E₁ E₂) (h₁ : p₁ ⊆ E₁)
    (h₂ : p₂ ⊆ E₂) : (p₁ ∪ p₂) ∩ E₂ = p₂ := by
  rw [Finset.union_comm]
  exact union_inter_left hd.symm h₂ h₁

/-- `max 0` is subadditive. -/
theorem max_zero_add_le (a b : ℝ) : max 0 (a + b) ≤ max 0 a + max 0 b :=
  max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- The flow lemma: for paths `π i`, `i ∈ s`, of a series-parallel network with real coefficients
`c i` and nonnegative edge weights `w`, some path `q` of the network satisfies
`max 0 (∑_{i ∈ s} c i) * w(q) ≤ ∑_{e ∈ E} max 0 (∑_{i ∈ s, e ∈ π i} c i) * w e`. -/
theorem exists_path_le {ι : Type} (c : ι → ℝ) (w : α → ℝ) (hw : ∀ e, 0 ≤ w e)
    {E : Finset α} {paths : Finset (Finset α)} (h : IsSeriesParallelPaths E paths) :
    ∀ (π : ι → Finset α) (s : Finset ι), (∀ i ∈ s, π i ∈ paths) →
      ∃ q ∈ paths, max 0 (∑ i ∈ s, c i) * ∑ e ∈ q, w e ≤
        ∑ e ∈ E, max 0 (∑ i ∈ s with e ∈ π i, c i) * w e := by
  induction h with
  | edge e =>
    intro π s hs
    refine ⟨{e}, Finset.mem_singleton_self _, ?_⟩
    have hf : (s.filter fun i => e ∈ π i) = s := by
      refine Finset.filter_true_of_mem fun i hi => ?_
      rw [Finset.mem_singleton.mp (hs i hi)]
      exact Finset.mem_singleton_self e
    simp [hf]
  | series h₁ h₂ hd ih₁ ih₂ =>
    rename_i E₁ E₂ paths₁ paths₂
    intro π s hs
    have hsub₁ := subset_of_mem_paths h₁
    have hsub₂ := subset_of_mem_paths h₂
    have hmem : ∀ i ∈ s, π i ∩ E₁ ∈ paths₁ ∧ π i ∩ E₂ ∈ paths₂ := by
      intro i hi
      obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := Finset.mem_image₂.mp (hs i hi)
      rw [← hp, union_inter_left hd (hsub₁ p₁ hp₁) (hsub₂ p₂ hp₂),
        union_inter_right hd (hsub₁ p₁ hp₁) (hsub₂ p₂ hp₂)]
      exact ⟨hp₁, hp₂⟩
    obtain ⟨q₁, hq₁, hle₁⟩ := ih₁ (fun i => π i ∩ E₁) s fun i hi => (hmem i hi).1
    obtain ⟨q₂, hq₂, hle₂⟩ := ih₂ (fun i => π i ∩ E₂) s fun i hi => (hmem i hi).2
    refine ⟨q₁ ∪ q₂, Finset.mem_image₂_of_mem hq₁ hq₂, ?_⟩
    have hdq : Disjoint q₁ q₂ := hd.mono (hsub₁ q₁ hq₁) (hsub₂ q₂ hq₂)
    have r₁ : ∑ e ∈ E₁, max 0 (∑ i ∈ s with e ∈ π i ∩ E₁, c i) * w e =
        ∑ e ∈ E₁, max 0 (∑ i ∈ s with e ∈ π i, c i) * w e := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hfe : (s.filter fun i => e ∈ π i ∩ E₁) = s.filter fun i => e ∈ π i :=
        Finset.filter_congr fun i _ => by simp [he]
      rw [hfe]
    have r₂ : ∑ e ∈ E₂, max 0 (∑ i ∈ s with e ∈ π i ∩ E₂, c i) * w e =
        ∑ e ∈ E₂, max 0 (∑ i ∈ s with e ∈ π i, c i) * w e := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hfe : (s.filter fun i => e ∈ π i ∩ E₂) = s.filter fun i => e ∈ π i :=
        Finset.filter_congr fun i _ => by simp [he]
      rw [hfe]
    rw [Finset.sum_union hdq, Finset.sum_union hd, mul_add]
    rw [r₁] at hle₁
    rw [r₂] at hle₂
    exact add_le_add hle₁ hle₂
  | parallel h₁ h₂ hd ih₁ ih₂ =>
    rename_i E₁ E₂ paths₁ paths₂
    intro π s hs
    have hsub₁ := subset_of_mem_paths h₁
    have hsub₂ := subset_of_mem_paths h₂
    have hs₂ : ∀ i ∈ s.filter (fun i => π i ∉ paths₁), π i ∈ paths₂ := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases Finset.mem_union.mp (hs i hi.1) with h | h
      · exact absurd h hi.2
      · exact h
    obtain ⟨q₁, hq₁, hle₁⟩ :=
      ih₁ π (s.filter fun i => π i ∈ paths₁) fun i hi => (Finset.mem_filter.mp hi).2
    obtain ⟨q₂, hq₂, hle₂⟩ := ih₂ π (s.filter fun i => π i ∉ paths₁) hs₂
    have r₁ : ∀ e ∈ E₁, (∑ i ∈ s with e ∈ π i, c i) =
        ∑ i ∈ (s.filter fun i => π i ∈ paths₁) with e ∈ π i, c i := by
      intro e he
      rw [Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun i hi => ?_) fun _ _ => rfl
      constructor
      · intro hei
        refine ⟨?_, hei⟩
        by_contra hn
        have h2 : π i ∈ paths₂ := hs₂ i (Finset.mem_filter.mpr ⟨hi, hn⟩)
        exact Finset.disjoint_left.mp hd he (hsub₂ _ h2 hei)
      · exact fun h => h.2
    have r₂ : ∀ e ∈ E₂, (∑ i ∈ s with e ∈ π i, c i) =
        ∑ i ∈ (s.filter fun i => π i ∉ paths₁) with e ∈ π i, c i := by
      intro e he
      rw [Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun i hi => ?_) fun _ _ => rfl
      constructor
      · intro hei
        refine ⟨fun h1 => ?_, hei⟩
        exact Finset.disjoint_left.mp hd (hsub₁ _ h1 hei) he
      · exact fun h => h.2
    have hE : ∑ e ∈ E₁ ∪ E₂, max 0 (∑ i ∈ s with e ∈ π i, c i) * w e =
        ∑ e ∈ E₁, max 0 (∑ i ∈ (s.filter fun i => π i ∈ paths₁) with e ∈ π i, c i) * w e +
          ∑ e ∈ E₂, max 0 (∑ i ∈ (s.filter fun i => π i ∉ paths₁) with e ∈ π i, c i) * w e := by
      rw [Finset.sum_union hd]
      congr 1
      · exact Finset.sum_congr rfl fun e he => by rw [r₁ e he]
      · exact Finset.sum_congr rfl fun e he => by rw [r₂ e he]
    have hV : ∑ i ∈ s, c i = ∑ i ∈ s.filter (fun i => π i ∈ paths₁), c i +
        ∑ i ∈ s.filter (fun i => π i ∉ paths₁), c i :=
      (Finset.sum_filter_add_sum_filter_not s _ c).symm
    rw [hE, hV]
    set V₁ := ∑ i ∈ s.filter (fun i => π i ∈ paths₁), c i
    set V₂ := ∑ i ∈ s.filter (fun i => π i ∉ paths₁), c i
    have hW₁ : 0 ≤ ∑ e ∈ q₁, w e := Finset.sum_nonneg fun e _ => hw e
    have hW₂ : 0 ≤ ∑ e ∈ q₂, w e := Finset.sum_nonneg fun e _ => hw e
    have hm := max_zero_add_le V₁ V₂
    have h0₁ : (0 : ℝ) ≤ max 0 V₁ := le_max_left _ _
    have h0₂ : (0 : ℝ) ≤ max 0 V₂ := le_max_left _ _
    by_cases hw₁₂ : ∑ e ∈ q₁, w e ≤ ∑ e ∈ q₂, w e
    · refine ⟨q₁, Finset.mem_union_left _ hq₁, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hw₁₂ h0₂, mul_le_mul_of_nonneg_right hm hW₁]
    · refine ⟨q₂, Finset.mem_union_right _ hq₂, ?_⟩
      have hw₂₁ : ∑ e ∈ q₂, w e ≤ ∑ e ∈ q₁, w e := le_of_lt (not_le.mp hw₁₂)
      nlinarith [mul_le_mul_of_nonneg_left hw₂₁ h0₁, mul_le_mul_of_nonneg_right hm hW₂]

end LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricUpper2
