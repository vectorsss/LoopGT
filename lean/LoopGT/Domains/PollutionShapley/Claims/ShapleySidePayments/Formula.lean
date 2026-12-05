module

public import LoopGT.Domains.PollutionShapley.Claims.ShapleySidePayments
public import LoopGT.Domains.PollutionShapley.Claims.MinimaxShapleyShift.Weights

/-!
# Claim `shapley_side_payments`: the Shapley value of the scaled game

The scaled cooperative game, with `x : Fin n → ℝ`, `x ≥ 0`, and `p_l = max(x_l - 1, 0)`:

  `w(K) = Σ_{l ∈ K} g(x_l, |K|) + |K| Σ_{l ∉ K} p_l`,

which is `v(K, 0, t)` of the Setup in units of `γ a² / ρ` (members emit
`max(0, ē_l - |K| a)`, outsiders their Nash emissions `max(0, ē_l - a)`).

Its Shapley value is

  `φ_i(w) = min(x_i, n)² / 2 + Σ_l max(x_l - n, 0) + D_n(x_i) - (1 / n) Σ_l D_n(x_l)`.

The proof. With `h_l(k) = g(x_l, k)`, a coalition `K ∋ i` of size `k` adds
`h_i(k) + Σ_{l ∈ K \ i} (h_l(k) - h_l(k - 1))` from the first part, and
`Σ_{l ∉ K} p_l - (k - 1) p_i` from the second. Counting coalitions by size,
`Σ_{K ∋ i, |K| = k} c(k) = 1 / n` and, for `l ≠ i`, `Σ_{K ∋ i, l, |K| = k} c(k) = (k - 1) / (n (n - 1))`,
so the first part gives `(1/n) Σ_{k=1}^n h_i(k) + Σ_{l ≠ i} T(x_l)` with
`T(x) = (1 / (n (n - 1))) Σ_{k=1}^n (k - 1) (g(x, k) - g(x, k - 1))
      = g(x, n) / n - (1 / (n (n - 1))) Σ_{k=1}^{n-1} g(x, k)` (Abel summation, `g(x, 0) = 0` for
`x ≥ 0`). The second part is `(Σ_l p_l - n p_i) / 2` (`MinimaxShapleyShift.sum_weight_shift`).
Then `(1/n) Σ_{k=1}^n g(x_i, k) - T(x_i) = (1/(n-1)) Σ_{k=1}^{n-1} g(x_i, k)`, and with
`g(x, n) = min(x, n)² / 2 + n max(x - n, 0)` the rest is algebra.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.ShapleySidePayments

/-- The scaled characteristic function `w(K) = Σ_{l ∈ K} g(x_l, |K|) + |K| Σ_{l ∉ K} p_l`,
`p_l = max(x_l - 1, 0)`. -/
def scaledValue {n : ℕ} (x : Fin n → ℝ) (K : Finset (Fin n)) : ℝ :=
  ∑ l ∈ K, kink (x l) K.card + (K.card : ℝ) * ∑ l ∈ Kᶜ, max (x l - 1) 0

/-- The Shapley value of `w`, with the weights of `Game.shapley`. -/
def scaledShapley {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ K ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun K => i ∈ K),
    ((n - K.card).factorial * (K.card - 1).factorial : ℝ) / (n.factorial : ℝ) *
      (scaledValue x K - scaledValue x (K.erase i))

open Finset
open LoopGT.PollutionShapley.MinimaxShapleyShift

/-- `g(x, k) = min(x, k)² / 2 + k max(x - k, 0)`. -/
theorem kink_eq_min_max (x k : ℝ) : kink x k = (min x k) ^ 2 / 2 + k * max (x - k) 0 := by
  unfold kink
  rcases le_total x k with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- The Shapley weights of the coalitions `K ∋ i` against a function of `|K|`. -/
theorem sum_weight_mul_card {n : ℕ} (i : Fin n) (F : ℕ → ℝ) :
    ∑ K ∈ (univ : Finset (Finset (Fin n))).filter (fun K => i ∈ K), weight n K * F K.card =
      (∑ m ∈ range n, F (m + 1)) / n := by
  have hn : n ≠ 0 := by have := i.pos; omega
  rw [sum_filter_mem_eq]
  have hcard : ∀ L ∈ (univ.erase i).powerset, weight n (insert i L) * F (insert i L).card =
      (fun m : ℕ => ((n - (m + 1)).factorial * m.factorial : ℝ) / (n.factorial : ℝ) *
        F (m + 1)) L.card := by
    intro L hL
    have hiL : i ∉ L := fun h => by
      have := (mem_powerset.mp hL) h; simp at this
    simp only [weight, card_insert_of_notMem hiL, Nat.add_sub_cancel]
  rw [sum_congr rfl hcard, Finset.sum_powerset_apply_card
    (fun m : ℕ => ((n - (m + 1)).factorial * m.factorial : ℝ) / (n.factorial : ℝ) * F (m + 1))]
  have hc : (univ.erase i).card = n - 1 := by simp
  rw [hc, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn), sum_div]
  refine sum_congr rfl (fun m hm => ?_)
  have hm' : m ≤ n - 1 := by have := mem_range.mp hm; omega
  have h1 := Nat.choose_mul_factorial_mul_factorial hm'
  have h2 := Nat.mul_factorial_pred hn
  have h3 : n - (m + 1) = n - 1 - m := by omega
  rw [nsmul_eq_mul, h3]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h1' : ((n - 1).choose m : ℝ) * m.factorial * (n - 1 - m).factorial =
      (n - 1).factorial := by exact_mod_cast h1
  have h2' : (n : ℝ) * (n - 1).factorial = n.factorial := by exact_mod_cast h2
  have hf : ((n - 1 - m).factorial : ℝ) ≠ 0 := by positivity
  have hg : (m.factorial : ℝ) ≠ 0 := by positivity
  have hc0 : ((n - 1).choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm').ne'
  rw [← h2', ← h1']
  field_simp

/-- The Shapley weights of the coalitions `K ∋ i, l`, `l ≠ i`, against a function of `|K|`. -/
theorem sum_weight_mul_mem {N : ℕ} (i l : Fin (N + 2)) (hli : l ≠ i) (F : ℕ → ℝ) :
    ∑ K ∈ (univ : Finset (Finset (Fin (N + 2)))).filter (fun K => i ∈ K),
        weight (N + 2) K * (if l ∈ K then F K.card else 0) =
      (∑ m ∈ range (N + 1), ((m : ℝ) + 1) * F (m + 2)) / (((N : ℝ) + 2) * ((N : ℝ) + 1)) := by
  rw [sum_filter_mem_eq]
  have hlU : l ∈ univ.erase i := by simp [hli]
  rw [← insert_erase hlU, sum_powerset_insert (notMem_erase l _)]
  have h0 : ∑ t ∈ ((univ.erase i).erase l).powerset, weight (N + 2) (insert i t) *
      (if l ∈ insert i t then F (insert i t).card else 0) = 0 := by
    refine sum_eq_zero (fun t ht => ?_)
    have hlt : l ∉ t := fun h => by have := (mem_powerset.mp ht) h; simp at this
    simp [hlt, hli]
  rw [h0, zero_add]
  have hcard : ∀ t ∈ ((univ.erase i).erase l).powerset,
      weight (N + 2) (insert i (insert l t)) *
        (if l ∈ insert i (insert l t) then F (insert i (insert l t)).card else 0) =
      (fun m : ℕ => ((N + 2 - (m + 2)).factorial * (m + 1).factorial : ℝ) /
        ((N + 2).factorial : ℝ) * F (m + 2)) t.card := by
    intro t ht
    have hlt : l ∉ t := fun h => by have := (mem_powerset.mp ht) h; simp at this
    have hit : i ∉ t := fun h => by have := (mem_powerset.mp ht) h; simp at this
    have hil : i ∉ insert l t := by simp [hit, Ne.symm hli]
    have hl : l ∈ insert i (insert l t) := by simp
    simp only [weight, card_insert_of_notMem hil, card_insert_of_notMem hlt, hl, ite_true]
    rw [show t.card + 1 + 1 = t.card + 2 by omega, show t.card + 2 - 1 = t.card + 1 by omega]
  rw [sum_congr rfl hcard, Finset.sum_powerset_apply_card
    (fun m : ℕ => ((N + 2 - (m + 2)).factorial * (m + 1).factorial : ℝ) /
      ((N + 2).factorial : ℝ) * F (m + 2))]
  have hc : ((univ.erase i).erase l).card = N := by
    rw [card_erase_of_mem hlU]; simp
  rw [hc, sum_div]
  refine sum_congr rfl (fun m hm => ?_)
  have hm' : m ≤ N := by have := mem_range.mp hm; omega
  have h1 := Nat.choose_mul_factorial_mul_factorial hm'
  have h3 : N + 2 - (m + 2) = N - m := by omega
  rw [nsmul_eq_mul, h3]
  have h1' : (N.choose m : ℝ) * m.factorial * (N - m).factorial = N.factorial := by
    exact_mod_cast h1
  have h2' : ((N + 2).factorial : ℝ) = ((N : ℝ) + 2) * ((N : ℝ) + 1) * N.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have h4 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * m.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf : ((N - m).factorial : ℝ) ≠ 0 := by positivity
  have hg : (m.factorial : ℝ) ≠ 0 := by positivity
  have hN : (N.factorial : ℝ) ≠ 0 := by positivity
  have hc0 : (N.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm').ne'
  rw [h2', h4, ← h1']
  field_simp

/-- Abel summation: `Σ_{m < M} (m + 1) (g(m + 2) - g(m + 1)) = M g(M + 1) - Σ_{m < M} g(m + 1)`. -/
theorem sum_range_abel (g : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ range M, ((m : ℝ) + 1) * (g (m + 2) - g (m + 1)) =
      M * g (M + 1) - ∑ m ∈ range M, g (m + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, sum_range_succ, ih]; push_cast; ring

/-- The marginal contribution of `i ∈ K` to `w`. -/
theorem scaledValue_sub_erase {n : ℕ} (x : Fin n → ℝ) {i : Fin n} {K : Finset (Fin n)}
    (hi : i ∈ K) :
    scaledValue x K - scaledValue x (K.erase i) =
      kink (x i) K.card +
        ∑ l ∈ univ.erase i, (if l ∈ K then
          kink (x l) K.card - kink (x l) ((K.card - 1 : ℕ) : ℝ) else 0) +
        (((∑ j, max (x j - 1) 0) - ∑ j ∈ K, max (x j - 1) 0) -
          ((K.card : ℝ) - 1) * max (x i - 1) 0) := by
  unfold scaledValue
  rw [card_erase_of_mem hi, sum_ite_mem]
  have hU : univ.erase i ∩ K = K.erase i := by ext l; simp
  have hc1 : ∀ s : Finset (Fin n), ∑ l ∈ sᶜ, max (x l - 1) 0 =
      (∑ j, max (x j - 1) 0) - ∑ j ∈ s, max (x j - 1) 0 :=
    fun s => eq_sub_of_add_eq (sum_compl_add_sum s _)
  have hk := sum_erase_eq_sub hi (f := fun l => kink (x l) K.card)
  have hp := sum_erase_eq_sub hi (f := fun l => max (x l - 1) 0)
  have hcast : ((K.card - 1 : ℕ) : ℝ) = (K.card : ℝ) - 1 :=
    Nat.cast_pred (card_pos.mpr ⟨i, hi⟩)
  rw [hU, sum_sub_distrib, hc1, hc1, hp, hk, hcast]
  ring

/-- The Shapley value of `w`, split into the three parts of the proof. -/
theorem scaledShapley_decomp {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    scaledShapley x i =
      (∑ m ∈ range n, kink (x i) ((m + 1 : ℕ) : ℝ)) / n +
        ∑ l ∈ univ.erase i, ∑ K ∈ (univ : Finset (Finset (Fin n))).filter (fun K => i ∈ K),
          weight n K * (if l ∈ K then
            kink (x l) K.card - kink (x l) ((K.card - 1 : ℕ) : ℝ) else 0) +
        ((∑ j, max (x j - 1) 0) - (n : ℝ) * max (x i - 1) 0) / 2 := by
  have h : scaledShapley x i = ∑ K ∈ (univ : Finset (Finset (Fin n))).filter (fun K => i ∈ K),
      weight n K * (scaledValue x K - scaledValue x (K.erase i)) := rfl
  rw [h, sum_congr rfl (fun K hK => by rw [scaledValue_sub_erase x (mem_filter.mp hK).2])]
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [sum_weight_shift, sum_comm, ← sum_weight_mul_card i (fun c => kink (x i) (c : ℝ))]

theorem scaledShapley_eq {n : ℕ} (x : Fin n → ℝ) (hx : ∀ l, 0 ≤ x l) (i : Fin n) :
    scaledShapley x i =
      (min (x i) n) ^ 2 / 2 + (∑ l, max (x l - n) 0) + transferIndex n (x i) -
        (∑ l, transferIndex n (x l)) / (n : ℝ) := by
  rw [scaledShapley_decomp]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · obtain rfl : n = 1 := by have := i.pos; omega
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hU : (univ : Finset (Fin 1)).erase 0 = ∅ := by
      ext l; simp [Subsingleton.elim l 0]
    rw [hU, sum_empty, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, sum_range_one,
      kink_eq_min_max]
    push_cast
    ring
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have hB : ∀ l ∈ (univ : Finset (Fin (N + 2))).erase i,
      ∑ K ∈ (univ : Finset (Finset (Fin (N + 2)))).filter (fun K => i ∈ K),
        weight (N + 2) K * (if l ∈ K then
          kink (x l) K.card - kink (x l) ((K.card - 1 : ℕ) : ℝ) else 0) =
      (((N : ℝ) + 1) * kink (x l) ((N + 2 : ℕ) : ℝ) -
        ∑ m ∈ range (N + 1), kink (x l) ((m + 1 : ℕ) : ℝ)) / (((N : ℝ) + 2) * ((N : ℝ) + 1)) := by
    intro l hl
    have h := sum_weight_mul_mem i l (ne_of_mem_erase hl)
      (fun c => kink (x l) (c : ℝ) - kink (x l) ((c - 1 : ℕ) : ℝ))
    have hab := sum_range_abel (fun m => kink (x l) (m : ℝ)) (N + 1)
    simp only [show ∀ m : ℕ, m + 2 - 1 = m + 1 from fun m => by omega] at h hab
    rw [h, hab, show N + 1 + 1 = N + 2 from rfl, Nat.cast_add_one N]
  rw [sum_congr rfl hB, sum_erase_eq_sub (mem_univ i)]
  have hD : ∀ y : ℝ, transferIndex (N + 2) y =
      (∑ m ∈ range (N + 1), kink y ((m + 1 : ℕ) : ℝ)) / ((N : ℝ) + 1) -
        ((N + 2 : ℕ) : ℝ) / 2 * max (y - 1) 0 - (min y ((N + 2 : ℕ) : ℝ)) ^ 2 / 2 := by
    intro y
    have hIco : ∑ k ∈ Ico 1 (N + 2), kink y (k : ℝ) =
        ∑ m ∈ range (N + 1), kink y ((m + 1 : ℕ) : ℝ) := by
      rw [sum_Ico_eq_sum_range]
      exact sum_congr (by simp) (fun m _ => by rw [add_comm])
    unfold transferIndex
    rw [hIco, show ((N + 2 : ℕ) : ℝ) - 1 = (N : ℝ) + 1 by push_cast; ring]
  have hper : ∀ l, ((N + 1 : ℝ) * kink (x l) ((N + 2 : ℕ) : ℝ) -
        ∑ m ∈ range (N + 1), kink (x l) ((m + 1 : ℕ) : ℝ)) / (((N : ℝ) + 2) * ((N : ℝ) + 1)) +
        max (x l - 1) 0 / 2 =
      max (x l - ((N + 2 : ℕ) : ℝ)) 0 - transferIndex (N + 2) (x l) / ((N + 2 : ℕ) : ℝ) := by
    intro l
    rw [hD, kink_eq_min_max (x l) ((N + 2 : ℕ) : ℝ)]
    push_cast
    field_simp
    ring
  have hsum : ∑ l, ((N + 1 : ℝ) * kink (x l) ((N + 2 : ℕ) : ℝ) -
        ∑ m ∈ range (N + 1), kink (x l) ((m + 1 : ℕ) : ℝ)) / (((N : ℝ) + 2) * ((N : ℝ) + 1)) +
        (∑ l, max (x l - 1) 0) / 2 =
      ∑ l, max (x l - ((N + 2 : ℕ) : ℝ)) 0 -
        (∑ l, transferIndex (N + 2) (x l)) / ((N + 2 : ℕ) : ℝ) := by
    rw [sum_div, sum_div, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun l _ => hper l)
  have hi : (∑ m ∈ range (N + 2), kink (x i) ((m + 1 : ℕ) : ℝ)) / ((N + 2 : ℕ) : ℝ) -
        ((N + 1 : ℝ) * kink (x i) ((N + 2 : ℕ) : ℝ) -
          ∑ m ∈ range (N + 1), kink (x i) ((m + 1 : ℕ) : ℝ)) / (((N : ℝ) + 2) * ((N : ℝ) + 1)) -
        ((N + 2 : ℕ) : ℝ) * max (x i - 1) 0 / 2 =
      (min (x i) ((N + 2 : ℕ) : ℝ)) ^ 2 / 2 + transferIndex (N + 2) (x i) := by
    rw [sum_range_succ, show N + 1 + 1 = N + 2 from rfl, hD,
      kink_eq_min_max (x i) ((N + 2 : ℕ) : ℝ)]
    push_cast
    field_simp
    ring
  linear_combination hi + hsum

end LoopGT.PollutionShapley.ShapleySidePayments
