module

public import LoopGT.Domains.MaximinShare.Claims.MmsThreeAgentsGoodsUpper1Over25.Stuck

/-!
# What is known of every instance without a good allocation

The lists `common27` and `common9` hold inequalities that follow from `First w P`, on the cells of
the three partitions and on the cells of two of them. So a case tree that starts from them and
from some more inequalities refutes those (`First.refute`, `First.cases9`).
-/

@[expose] public section

namespace LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over25

variable {ι : Type} [Fintype ι] {w : Fin 3 → ι → ℝ} {P : Fin 3 → ι → Fin 3}

theorem bval_bundle {cell : ι → ℕ} {u : ℕ → ι → ℝ} {p : ι → Fin 3} {i : Fin 3} {m : ℕ}
    (h : ∀ t, m.testBit (cell t) = decide (p t = i)) (a : ℕ) :
    bval cell u a m = ∑ t, if p t = i then u a t else 0 := by
  unfold bval
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h t]
  simp

theorem linOK_one (a m : ℕ) (ha : a ≤ 2) : linOK [(1, a, m)] 0 = true := by
  simp [linOK, linSize, ha]

theorem lin_ge {cell : ι → ℕ} {u : ℕ → ι → ℝ} {a m c : ℕ} (ha : a ≤ 2) (hc : c ≤ 4096)
    (h : (c : ℝ) ≤ bval cell u a m) : (Lit.lin [] c [(1, a, m)] 0).Holds cell u :=
  ⟨by simp [linOK, linSize, hc], linOK_one a m ha, by simpa [linVal] using h⟩

theorem lin_le {cell : ι → ℕ} {u : ℕ → ι → ℝ} {a m c : ℕ} (ha : a ≤ 2) (hc : c ≤ 4096)
    (h : bval cell u a m ≤ c) : (Lit.lin [(1, a, m)] 0 [] c).Holds cell u :=
  ⟨linOK_one a m ha, by simp [linOK, linSize, hc], by simpa [linVal] using h⟩

/-! ## The cells of three partitions -/

/-- The bundle `i` of the agent `k`. -/
def mask27 (k i : Fin 3) : ℕ :=
  ![![511, 261632, 133955584], ![1838599, 14708792, 117670336],
    ![19173961, 38347922, 76695844]] k i

omit [Fintype ι] in
theorem testBit_mask27 (k i : Fin 3) (t : ι) :
    (mask27 k i).testBit (cell27 P t) = decide (P k t = i) := by
  have key : ∀ k i p0 p1 p2 : Fin 3, (mask27 k i).testBit (9 * p0.val + 3 * p1.val + p2.val) =
      decide (![p0, p1, p2] k = i) := by
    decide +kernel
  rw [cell27, key]
  fin_cases k <;> rfl

theorem bval_mask27 (k i : Fin 3) (a : ℕ) :
    bval (cell27 P) (fun a => w (role 0 1 a)) a (mask27 k i) =
      ∑ t, if P k t = i then w (role 0 1 a) t else 0 :=
  bval_bundle (testBit_mask27 k i) a

theorem role_val (k : Fin 3) : role 0 1 k.val = k := by
  revert k
  decide

theorem First.ge27 (h : First w P) (k i : Fin 3) :
    (Lit.lin [] 25 [(1, k.val, mask27 k i)] 0).Holds (cell27 P) fun a => w (role 0 1 a) := by
  refine lin_ge (by omega) (by norm_num) ?_
  rw [bval_mask27, role_val, h.part]
  norm_num

theorem First.le27 (h : First w P) (k i : Fin 3) :
    (Lit.lin [(1, k.val, mask27 k i)] 0 [] 25).Holds (cell27 P) fun a => w (role 0 1 a) := by
  refine lin_le (by omega) (by norm_num) ?_
  rw [bval_mask27, role_val, h.part]
  norm_num

theorem First.acc27 (h : First w P) (k i : Fin 3) :
    (Lit.acc k.val (mask27 k i)).Holds (cell27 P) fun a => w (role 0 1 a) := by
  refine ⟨by omega, ?_⟩
  rw [bval_mask27, role_val, h.part]
  norm_num [rho]

theorem First.less27 (h : First w P) (e k i : Fin 3) (hek : e ≠ k) (hi : i ≠ 0) :
    (Lit.less e.val (mask27 k i)).Holds (cell27 P) fun a => w (role 0 1 a) := by
  refine ⟨by omega, ?_⟩
  rw [bval_mask27, role_val]
  exact (h.first k e hek i hi).trans_eq (by norm_num [rho])

/-- What is known of the bundles of the three partitions. -/
def common27 : List (List Lit) :=
  [[.lin [] 25 [(1, 0, 511)] 0, .lin [] 25 [(1, 0, 261632)] 0, .lin [] 25 [(1, 0, 133955584)] 0,
    .lin [] 25 [(1, 1, 1838599)] 0, .lin [] 25 [(1, 1, 14708792)] 0,
    .lin [] 25 [(1, 1, 117670336)] 0, .lin [] 25 [(1, 2, 19173961)] 0,
    .lin [] 25 [(1, 2, 38347922)] 0, .lin [] 25 [(1, 2, 76695844)] 0],
  [.lin [(1, 0, 511)] 0 [] 25, .lin [(1, 0, 261632)] 0 [] 25, .lin [(1, 0, 133955584)] 0 [] 25,
    .lin [(1, 1, 1838599)] 0 [] 25, .lin [(1, 1, 14708792)] 0 [] 25,
    .lin [(1, 1, 117670336)] 0 [] 25, .lin [(1, 2, 19173961)] 0 [] 25,
    .lin [(1, 2, 38347922)] 0 [] 25, .lin [(1, 2, 76695844)] 0 [] 25],
  [.acc 0 511, .acc 0 261632, .acc 0 133955584, .acc 1 1838599, .acc 1 14708792,
    .acc 1 117670336, .acc 2 19173961, .acc 2 38347922, .acc 2 76695844],
  [.less 1 261632, .less 1 133955584, .less 2 261632, .less 2 133955584, .less 0 14708792,
    .less 0 117670336, .less 2 14708792, .less 2 117670336, .less 0 38347922, .less 0 76695844,
    .less 1 38347922, .less 1 76695844]]

theorem First.common27 (h : First w P) :
    ∀ l ∈ common27, ∀ e ∈ l, e.Holds (cell27 P) fun a => w (role 0 1 a) := by
  simp only [MmsThreeAgentsGoodsUpper1Over25.common27, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  refine ⟨⟨h.ge27 0 0, h.ge27 0 1, h.ge27 0 2, h.ge27 1 0, h.ge27 1 1, h.ge27 1 2, h.ge27 2 0,
    h.ge27 2 1, h.ge27 2 2⟩, ⟨h.le27 0 0, h.le27 0 1, h.le27 0 2, h.le27 1 0, h.le27 1 1,
    h.le27 1 2, h.le27 2 0, h.le27 2 1, h.le27 2 2⟩, ⟨h.acc27 0 0, h.acc27 0 1, h.acc27 0 2,
    h.acc27 1 0, h.acc27 1 1, h.acc27 1 2, h.acc27 2 0, h.acc27 2 1, h.acc27 2 2⟩,
    h.less27 1 0 1 ?_ ?_, h.less27 1 0 2 ?_ ?_, h.less27 2 0 1 ?_ ?_, h.less27 2 0 2 ?_ ?_,
    h.less27 0 1 1 ?_ ?_, h.less27 0 1 2 ?_ ?_, h.less27 2 1 1 ?_ ?_, h.less27 2 1 2 ?_ ?_,
    h.less27 0 2 1 ?_ ?_, h.less27 0 2 2 ?_ ?_, h.less27 1 2 1 ?_ ?_, h.less27 1 2 2 ?_ ?_⟩ <;>
    decide

/-- A case tree refutes inequalities on the cells of the three partitions. -/
theorem First.refute (h : First w P) {b : List (List Lit)}
    (hb : ∀ l ∈ b, ∀ e ∈ l, e.Holds (cell27 P) fun a => w (role 0 1 a)) {t : Tree}
    (ht : t.check 27 (MmsThreeAgentsGoodsUpper1Over25.common27 ++ b) [] [] = true) : False := by
  obtain ⟨l, hl, -⟩ := t.check_sound cell27_lt (fun a t => h.nonneg _ _)
    (fun a b ha hb hab m k hmk hm hk => h.toStuck.cut (by decide) cell27_lt a b ha hb hab m k hmk
      hm hk) (base := MmsThreeAgentsGoodsUpper1Over25.common27 ++ b)
    (fun l hl => (List.mem_append.1 hl).elim (h.common27 l) (hb l)) [] (by simp) ht
  simp at hl

/-! ## The cells of two partitions -/

/-- The pattern of two partitions whose bundles `0` share little: for the agents `0` and `1`, whose
partitions they are, and `2`, twice the value of the cell in both bundles `0`, for the three agents
together, plus `108`, is at most what the bundles `0` are worth to the agents that do not own
them. -/
def pat0 : List Lit :=
  [.lin [(2, 0, 1), (2, 1, 1), (2, 2, 1)] 108 [(1, 0, 73), (1, 1, 7), (1, 2, 7), (1, 2, 73)] 0]

/-- The row `i` of the nine cells. -/
def rowMask (i : Fin 3) : ℕ := ![7, 56, 448] i

/-- The column `i` of the nine cells. -/
def colMask (i : Fin 3) : ℕ := ![73, 146, 292] i

theorem bval_row (r c i : Fin 3) (a : ℕ) :
    bval (cell9 P r c false false) (fun a => w (role r c a)) a (rowMask i) =
      ∑ t, if P r t = i then w (role r c a) t else 0 := by
  refine bval_bundle (fun t => ?_) a
  simp only [cell9, lab]
  generalize P r t = p
  generalize P c t = q
  revert i p q
  decide

theorem bval_col (r c i : Fin 3) (a : ℕ) :
    bval (cell9 P r c false false) (fun a => w (role r c a)) a (colMask i) =
      ∑ t, if P c t = i then w (role r c a) t else 0 := by
  refine bval_bundle (fun t => ?_) a
  simp only [cell9, lab]
  generalize P r t = p
  generalize P c t = q
  revert i p q
  decide

theorem bval_all (r c : Fin 3) (a : ℕ) :
    bval (cell9 P r c false false) (fun a => w (role r c a)) a 511 =
      ∑ t, w (role r c a) t := by
  unfold bval
  refine Finset.sum_congr rfl fun t _ => ?_
  have : Nat.testBit 511 (cell9 P r c false false t) = true := by
    simp only [cell9, lab]
    generalize P r t = p
    generalize P c t = q
    revert p q
    decide
  simp [this]

/-- What is known of the bundles of two partitions, if they do not have the pattern `pat0`. -/
def common9 : List (List Lit) :=
  [[.lin [] 25 [(1, 0, 7)] 0, .lin [] 25 [(1, 0, 56)] 0, .lin [] 25 [(1, 0, 448)] 0,
    .lin [] 25 [(1, 1, 73)] 0, .lin [] 25 [(1, 1, 146)] 0, .lin [] 25 [(1, 1, 292)] 0,
    .lin [] 75 [(1, 2, 511)] 0,
    .lin [(1, 0, 73), (1, 1, 7), (1, 2, 7), (1, 2, 73)] 0 [(2, 0, 1), (2, 1, 1), (2, 2, 1)] 108],
  [.lin [(1, 0, 7)] 0 [] 25, .lin [(1, 0, 56)] 0 [] 25, .lin [(1, 0, 448)] 0 [] 25,
    .lin [(1, 1, 73)] 0 [] 25, .lin [(1, 1, 146)] 0 [] 25, .lin [(1, 1, 292)] 0 [] 25,
    .lin [(1, 2, 511)] 0 [] 75],
  [.acc 0 7, .acc 0 56, .acc 0 448, .acc 1 73, .acc 1 146, .acc 1 292],
  [.less 1 56, .less 1 448, .less 2 56, .less 2 448, .less 0 146, .less 0 292, .less 2 146,
    .less 2 292]]

/-- A case tree leaves only the listed cases of two partitions, and the pattern `pat0`. -/
theorem First.cases9 (h : First w P) {opens : List (List Lit)} {t : Tree}
    (ht : t.check 9 common9 opens [] = true) {r c : Fin 3} (hrc : r ≠ c) :
    View w P pat0 r c false false ∨ ∃ l ∈ opens, View w P l r c false false := by
  by_cases h0 : View w P pat0 r c false false
  · exact Or.inl h0
  refine Or.inr (t.check_sound (fun t => cell9_lt r c false false t) (fun a t => h.nonneg _ _)
    (fun a b ha hb hab m k hmk hm hk => h.toStuck.cut hrc (fun t => cell9_lt r c false false t)
      a b ha hb hab m k hmk hm hk) (base := common9) ?_ [] (by simp) ht)
  have r0 : (fun a => w (role r c a)) 0 = w r := rfl
  have r1 : (fun a => w (role r c a)) 1 = w c := rfl
  have hr (a : ℕ) (ha : a ≤ 2) (ha0 : a ≠ 0) : role r c a ≠ r :=
    role_ne (b := 0) hrc ha (by omega) ha0
  have hc (a : ℕ) (ha : a ≤ 2) (ha1 : a ≠ 1) : role r c a ≠ c :=
    role_ne (b := 1) hrc ha (by omega) ha1
  have row (i : Fin 3) : bval (cell9 P r c false false) (fun a => w (role r c a)) 0
      (rowMask i) = 25 := by
    rw [bval_row]
    exact h.part r i
  have col (i : Fin 3) : bval (cell9 P r c false false) (fun a => w (role r c a)) 1
      (colMask i) = 25 := by
    rw [bval_col]
    exact h.part c i
  have all : bval (cell9 P r c false false) (fun a => w (role r c a)) 2 511 = 75 := by
    rw [bval_all]
    exact h.total _
  have hrho : (rho : ℝ) = 24 := by norm_num [rho]
  have lessRow (a : ℕ) (ha : a ≤ 2) (ha0 : a ≠ 0) (i : Fin 3) (hi : i ≠ 0) :
      (Lit.less a (rowMask i)).Holds (cell9 P r c false false) fun a => w (role r c a) :=
    ⟨ha, by rw [bval_row, hrho]; exact h.first r _ (hr a ha ha0) i hi⟩
  have lessCol (a : ℕ) (ha : a ≤ 2) (ha1 : a ≠ 1) (i : Fin 3) (hi : i ≠ 0) :
      (Lit.less a (colMask i)).Holds (cell9 P r c false false) fun a => w (role r c a) :=
    ⟨ha, by rw [bval_col, hrho]; exact h.first c _ (hc a ha ha1) i hi⟩
  have geRow (i : Fin 3) : (Lit.lin [] 25 [(1, 0, rowMask i)] 0).Holds
      (cell9 P r c false false) fun a => w (role r c a) :=
    lin_ge (by norm_num) (by norm_num) (by rw [row]; norm_num)
  have geCol (i : Fin 3) : (Lit.lin [] 25 [(1, 1, colMask i)] 0).Holds
      (cell9 P r c false false) fun a => w (role r c a) :=
    lin_ge (by norm_num) (by norm_num) (by rw [col]; norm_num)
  have leRow (i : Fin 3) : (Lit.lin [(1, 0, rowMask i)] 0 [] 25).Holds
      (cell9 P r c false false) fun a => w (role r c a) :=
    lin_le (by norm_num) (by norm_num) (by rw [row]; norm_num)
  have leCol (i : Fin 3) : (Lit.lin [(1, 1, colMask i)] 0 [] 25).Holds
      (cell9 P r c false false) fun a => w (role r c a) :=
    lin_le (by norm_num) (by norm_num) (by rw [col]; norm_num)
  have accRow (i : Fin 3) : (Lit.acc 0 (rowMask i)).Holds
      (cell9 P r c false false) fun a => w (role r c a) :=
    ⟨by norm_num, by rw [row, hrho]; norm_num⟩
  have accCol (i : Fin 3) : (Lit.acc 1 (colMask i)).Holds
      (cell9 P r c false false) fun a => w (role r c a) :=
    ⟨by norm_num, by rw [col, hrho]; norm_num⟩
  simp only [common9, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨⟨geRow 0, geRow 1, geRow 2, geCol 0, geCol 1, geCol 2,
    lin_ge (by norm_num) (by norm_num) (by rw [all]; norm_num), rfl, rfl, ?_⟩,
    ⟨leRow 0, leRow 1, leRow 2, leCol 0, leCol 1, leCol 2,
    lin_le (by norm_num) (by norm_num) (by rw [all]; norm_num)⟩,
    ⟨accRow 0, accRow 1, accRow 2, accCol 0, accCol 1, accCol 2⟩,
    lessRow 1 ?_ ?_ 1 ?_, lessRow 1 ?_ ?_ 2 ?_, lessRow 2 ?_ ?_ 1 ?_, lessRow 2 ?_ ?_ 2 ?_,
    lessCol 0 ?_ ?_ 1 ?_, lessCol 0 ?_ ?_ 2 ?_, lessCol 2 ?_ ?_ 1 ?_, lessCol 2 ?_ ?_ 2 ?_⟩
  · by_contra hlt
    refine h0 fun e he => ?_
    rw [pat0, List.mem_singleton] at he
    subst he
    exact ⟨rfl, rfl, (not_le.1 hlt).le⟩
  all_goals decide

/-! ## Changing the numbers -/

/-- The pattern `pat0` does not depend on the numbers of the bundles `1` and `2`. -/
theorem view_pat0 {r c : Fin 3} {x y : Bool} (h : View w P pat0 r c x y) (x' y' : Bool) :
    View w P pat0 r c x' y' := by
  refine view_of_same h ?_
  generalize (x ^^ x') = a
  generalize (y ^^ y') = b
  revert a b
  decide

/-- Two agents can be numbered `0` and `1`, and their bundles so that a pattern fits. -/
theorem First.normalize (h : First w P) {l : List Lit} {r c : Fin 3} {x y : Bool} (hrc : r ≠ c)
    (hl : View w P l r c x y) : ∃ (w' : Fin 3 → ι → ℝ) (P' : Fin 3 → ι → Fin 3), First w' P' ∧
      View w' P' l 0 1 false false ∧ ∀ (l' : List Lit) (r' c' : Fin 3) (x' y' : Bool), r' ≠ c' →
        View w' P' l' r' c' x' y' → ∃ r'' c'' x'' y'', r'' ≠ c'' ∧ View w P l' r'' c'' x'' y'' := by
  obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = r ∧ σ 1 = c := by
    clear hl
    revert hrc r c
    decide
  refine ⟨_, _, h.renumber σ ![x, y, false], ?_, fun l' r' c' x' y' hrc' h' => ?_⟩
  · rw [view_renumber σ ![x, y, false] (by decide), h0, h1]
    simpa using hl
  · exact ⟨_, _, _, _, σ.injective.ne hrc', (view_renumber σ ![x, y, false] hrc' x' y').1 h'⟩

/-- The bundles `1` and `2` of the agent `2` can be exchanged. -/
theorem First.exchange (h : First w P) (q : Bool) : ∃ P' : Fin 3 → ι → Fin 3, First w P' ∧
    ∀ (l : List Lit) (r c : Fin 3) (x y : Bool), r ≠ c →
      (View w P' l r c x y ↔
        View w P l r c (x ^^ ![false, false, q] r) (y ^^ ![false, false, q] c)) :=
  ⟨_, h.renumber (Equiv.refl _) ![false, false, q], fun _ _ _ x y hrc =>
    view_renumber (Equiv.refl _) ![false, false, q] hrc x y⟩

/-- A pattern in the view of two agents, in tables. -/
theorem View.holds_table {l : List Lit} {r c : Fin 3} {x y : Bool} {b : List (List Lit)}
    (h : View w P l r c x y) (hrc : r ≠ c)
    (hs : sameLits 27 (fun i => 3 * labNat x (coord r.val i) + labNat y (coord c.val i))
      (fun a => (role r c a).val) l b.flatten = true) :
    ∀ l' ∈ b, ∀ e ∈ l', e.Holds (cell27 P) fun a => w (role 0 1 a) :=
  fun l' hl' e he => h.holds27 hrc hs e (List.mem_flatten.2 ⟨l', hl', he⟩)

end LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over25
