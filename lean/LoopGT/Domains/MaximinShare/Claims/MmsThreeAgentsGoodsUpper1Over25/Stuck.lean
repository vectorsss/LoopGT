module

public import LoopGT.Domains.MaximinShare.Claims.MmsThreeAgentsGoodsUpper1Over25.Check

/-!
# Items without a good allocation

Three agents value finitely many items. Each agent `k` has a partition `P k` of the items into
three bundles that are worth `25` to her, and `Stuck w P` says that no allocation gives every agent
`rho`, that is `24`. Then, for each agent, the other two accept the same bundle of her partition
and no other (`Stuck.exists_first`); `First w P` says that this is the bundle `0` of each partition.

The view of two agents `r` and `c` (`View`) cuts the items into the nine cells of their partitions,
where the bundles `1` and `2` of either may be exchanged, and calls `r`, `c` and the third agent
`0`, `1` and `2`. A pattern is a list of inequalities on such cells.
-/

@[expose] public section

namespace LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over25

variable {ι : Type} [Fintype ι]

theorem sum_sum_ite (p : ι → Fin 3) (f : ι → ℝ) :
    ∑ i : Fin 3, ∑ t, (if p t = i then f t else 0) = ∑ t, f t := by
  rw [Finset.sum_comm]
  simp

/-- Items whose value `w k t` to the agent `k` is nonnegative, and partitions `P k` in three bundles
worth `25` to their owner `k`, such that no allocation gives every agent `24`. -/
structure Stuck (w : Fin 3 → ι → ℝ) (P : Fin 3 → ι → Fin 3) : Prop where
  /-- The values are nonnegative. -/
  nonneg : ∀ k t, 0 ≤ w k t
  /-- The bundles of the agent `k` are worth `25` to her. -/
  part : ∀ k i, ∑ t, (if P k t = i then w k t else 0) = 25
  /-- No allocation gives every agent `24`. -/
  noAlloc : ∀ A : ι → Fin 3, ∃ k, ∑ t, (if A t = k then w k t else 0) < 24

variable {w : Fin 3 → ι → ℝ} {P : Fin 3 → ι → Fin 3}

theorem Stuck.total (h : Stuck w P) (k : Fin 3) : ∑ t, w k t = 75 := by
  rw [← sum_sum_ite (P k) (w k)]
  simp only [h.part, Fin.sum_univ_three]
  norm_num

/-- If `e` accepts a bundle of the agent `k`, then the third agent accepts no other. -/
theorem Stuck.lt_of_le (h : Stuck w P) {k e f : Fin 3} (hke : k ≠ e) (hkf : k ≠ f) (hef : e ≠ f)
    {i j : Fin 3} (hij : i ≠ j) (hi : 24 ≤ ∑ t, if P k t = i then w e t else 0) :
    ∑ t, (if P k t = j then w f t else 0) < 24 := by
  obtain ⟨l, hli, hlj, hl⟩ : ∃ l, l ≠ i ∧ l ≠ j ∧ ∀ m : Fin 3, m = i ∨ m = j ∨ m = l := by
    clear hi
    revert i j
    decide
  obtain ⟨g, hg⟩ := h.noAlloc fun t => if P k t = i then e else if P k t = j then f else k
  have hg3 : g = k ∨ g = e ∨ g = f := by
    clear hg hi
    revert k e f g
    decide
  rcases hg3 with rfl | rfl | rfl
  · exfalso
    have h24 := h.part g l
    refine absurd hg (not_lt.2 ?_)
    rw [show (24 : ℝ) = 25 - 1 by norm_num, ← h24]
    refine (sub_le_self _ zero_le_one).trans_eq (Finset.sum_congr rfl fun t _ => ?_)
    rcases hl (P g t) with ht | ht | ht <;>
      simp [ht, hli, hlj, hij.symm, hli.symm, hlj.symm, hke.symm, hkf.symm]
  · refine absurd hg (not_lt.2 (hi.trans_eq (Finset.sum_congr rfl fun t _ => ?_)))
    rcases hl (P k t) with ht | ht | ht <;>
      simp [ht, hli, hlj, hij.symm, hke, hef.symm]
  · refine lt_of_eq_of_lt (Finset.sum_congr rfl fun t _ => ?_) hg
    rcases hl (P k t) with ht | ht | ht <;>
      simp [ht, hli, hlj, hij, hij.symm, hkf, hef]

/-- Some bundle of any partition is worth at least `24`. -/
theorem Stuck.exists_le (h : Stuck w P) (k e : Fin 3) :
    ∃ i, 24 ≤ ∑ t, if P k t = i then w e t else 0 := by
  by_contra! hlt
  have hs := sum_sum_ite (P k) (w e)
  rw [h.total, Fin.sum_univ_three] at hs
  have h0 := hlt 0
  have h1 := hlt 1
  have h2 := hlt 2
  linarith

/-- The agents other than `k` accept only one of the bundles of the agent `k`, the same. -/
theorem Stuck.exists_first (h : Stuck w P) (k : Fin 3) :
    ∃ i, ∀ e, e ≠ k → ∀ j, j ≠ i → ∑ t, (if P k t = j then w e t else 0) < 24 := by
  obtain ⟨e, f, hke, hkf, hef, h3⟩ : ∃ e f : Fin 3, k ≠ e ∧ k ≠ f ∧ e ≠ f ∧
      ∀ g, g ≠ k → g = e ∨ g = f := by
    revert k
    decide
  obtain ⟨i, hi⟩ := h.exists_le k e
  obtain ⟨i', hi'⟩ := h.exists_le k f
  have hii : i' = i := by
    by_contra hne
    exact absurd hi' (not_le.2 (h.lt_of_le hke hkf hef (Ne.symm hne) hi))
  subst hii
  refine ⟨i', fun g hg j hj => ?_⟩
  rcases h3 g hg with rfl | rfl
  · exact h.lt_of_le hkf hke hef.symm hj.symm hi'
  · exact h.lt_of_le hke hkf hef hj.symm hi

/-- The same with the agents and the bundles renumbered. -/
theorem Stuck.renumber (h : Stuck w P) (σ : Equiv.Perm (Fin 3)) (p : Fin 3 → Equiv.Perm (Fin 3)) :
    Stuck (fun k => w (σ k)) fun k t => p k (P (σ k) t) where
  nonneg k := h.nonneg (σ k)
  part k i := by simpa [Equiv.eq_symm_apply] using h.part (σ k) ((p k).symm i)
  noAlloc A := by
    obtain ⟨k, hk⟩ := h.noAlloc fun t => σ (A t)
    refine ⟨σ.symm k, lt_of_eq_of_lt ?_ hk⟩
    simp [Equiv.eq_symm_apply]

/-- `Stuck`, where the agents other than `k` accept no bundle of `P k` but the bundle `0`. -/
structure First (w : Fin 3 → ι → ℝ) (P : Fin 3 → ι → Fin 3) : Prop extends Stuck w P where
  /-- The agents other than `k` accept no bundle of `P k` but the bundle `0`. -/
  first : ∀ k e, e ≠ k → ∀ j, j ≠ 0 → ∑ t, (if P k t = j then w e t else 0) < 24

/-- The bundles `1` and `2` exchanged, if `z` is `true`. -/
def lab (z : Bool) : Equiv.Perm (Fin 3) := if z then Equiv.swap 1 2 else Equiv.refl _

theorem First.renumber (h : First w P) (σ : Equiv.Perm (Fin 3)) (z : Fin 3 → Bool) :
    First (fun k => w (σ k)) fun k t => lab (z k) (P (σ k) t) where
  toStuck := h.toStuck.renumber σ fun k => lab (z k)
  first k e he j hj := by
    have := h.first (σ k) (σ e) (σ.injective.ne he) ((lab (z k)).symm j) (by
      generalize z k = b
      revert j b
      decide)
    simpa [Equiv.eq_symm_apply] using this

/-! ## Views -/

/-- The agents `r`, `c` and the third one, numbered `0`, `1` and `2`. -/
def role (r c : Fin 3) : ℕ → Fin 3
  | 0 => r
  | 1 => c
  | _ => -(r + c)

theorem role_ne {r c : Fin 3} (hrc : r ≠ c) {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hab : a ≠ b) :
    role r c a ≠ role r c b := by
  revert hrc r c
  interval_cases a <;> interval_cases b <;> first
    | exact absurd rfl hab
    | decide

/-- The cell of an item in the partitions of `r`, whose bundles are the rows, and of `c`, whose
bundles are the columns. The bundles `1` and `2` are exchanged if `x` or `y` is `true`. -/
def cell9 (P : Fin 3 → ι → Fin 3) (r c : Fin 3) (x y : Bool) (t : ι) : ℕ :=
  3 * (lab x (P r t)).val + (lab y (P c t)).val

/-- The cell of an item in the partitions of all three agents. -/
def cell27 (P : Fin 3 → ι → Fin 3) (t : ι) : ℕ :=
  9 * (P 0 t).val + 3 * (P 1 t).val + (P 2 t).val

omit [Fintype ι] in
theorem cell9_lt (r c : Fin 3) (x y : Bool) (t : ι) : cell9 P r c x y t < 9 := by
  unfold cell9
  omega

omit [Fintype ι] in
theorem cell27_lt (t : ι) : cell27 P t < 27 := by
  unfold cell27
  omega

/-- The inequalities of a list hold in the view of `r` and `c`. -/
def View (w : Fin 3 → ι → ℝ) (P : Fin 3 → ι → Fin 3) (l : List Lit) (r c : Fin 3) (x y : Bool) :
    Prop :=
  ∀ e ∈ l, e.Holds (cell9 P r c x y) fun a => w (role r c a)

theorem view_renumber {l : List Lit} (σ : Equiv.Perm (Fin 3)) (z : Fin 3 → Bool) {r c : Fin 3}
    (hrc : r ≠ c) (x y : Bool) :
    View (fun k => w (σ k)) (fun k t => lab (z k) (P (σ k) t)) l r c x y ↔
      View w P l (σ r) (σ c) (x ^^ z r) (y ^^ z c) := by
  have hl (x y : Bool) (i : Fin 3) : lab x (lab y i) = lab (x ^^ y) i := by
    revert x y i
    decide
  have hw : (fun a => w (σ (role r c a))) = fun a => w (role (σ r) (σ c) a) := by
    have h3 : σ (-(r + c)) = -(σ r + σ c) := by
      revert hrc r c
      revert σ
      decide
    funext a
    match a with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => simp only [role, h3]
  have hc : cell9 (fun k t => lab (z k) (P (σ k) t)) r c x y =
      cell9 P (σ r) (σ c) (x ^^ z r) (y ^^ z c) := by
    funext t
    simp only [cell9, hl]
  simp only [View, hw, hc]

/-! ## Two disjoint bundles -/

/-- Two agents who accept disjoint bundles leave a bundle to the third that she does not accept. -/
theorem Stuck.cut (h : Stuck w P) {r c : Fin 3} (hrc : r ≠ c) {n : ℕ} {cell : ι → ℕ}
    (hcell : ∀ t, cell t < n) (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hab : a ≠ b) (m k : ℕ)
    (hmk : m &&& k = 0) (hm : (rho : ℝ) ≤ bval cell (fun a => w (role r c a)) a m)
    (hk : (rho : ℝ) ≤ bval cell (fun a => w (role r c a)) b k) :
    bval cell (fun a => w (role r c a)) (3 - (a + b)) ((2 ^ n - 1) ^^^ (m ||| k)) < rho := by
  have h23 : (rho : ℝ) = 24 := by norm_num [rho]
  rw [h23] at hm hk ⊢
  have hdisj (i : ℕ) : m.testBit i = true → k.testBit i = false := fun h1 => by
    have := congrArg (fun z => z.testBit i) hmk
    simpa [h1] using this
  have hab1 := role_ne hrc ha hb hab
  have hac1 := role_ne hrc ha (show 3 - (a + b) ≤ 2 by omega) (by omega)
  have hbc1 := role_ne hrc hb (show 3 - (a + b) ≤ 2 by omega) (by omega)
  obtain ⟨g, hg⟩ := h.noAlloc fun t =>
    if m.testBit (cell t) then role r c a else if k.testBit (cell t) then role r c b
      else role r c (3 - (a + b))
  have hg3 : g = role r c a ∨ g = role r c b ∨ g = role r c (3 - (a + b)) := by
    generalize role r c a = a' at *
    generalize role r c b = b' at *
    generalize role r c (3 - (a + b)) = c' at *
    clear hg hm hk
    revert a' b' c' g
    decide
  unfold bval at hm hk ⊢
  rcases hg3 with rfl | rfl | rfl
  · refine absurd hg (not_lt.2 (hm.trans_eq (Finset.sum_congr rfl fun t _ => ?_)))
    cases h1 : m.testBit (cell t) <;> cases h2 : k.testBit (cell t) <;>
      simp [hab1.symm, hac1.symm]
  · refine absurd hg (not_lt.2 (hk.trans_eq (Finset.sum_congr rfl fun t _ => ?_)))
    have := hdisj (cell t)
    cases h1 : m.testBit (cell t) <;> cases h2 : k.testBit (cell t) <;>
      simp_all [hbc1.symm]
  · refine lt_of_eq_of_lt (Finset.sum_congr rfl fun t _ => ?_) hg
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
      decide_eq_true (hcell t)]
    cases h1 : m.testBit (cell t) <;> cases h2 : k.testBit (cell t) <;>
      simp [hac1, hbc1]

/-! ## Patterns in other cells -/

/-- The two bundles agree: the digit `i` of `m'` is the digit `φ i` of `m`. -/
def sameMask (n : ℕ) (φ : ℕ → ℕ) (m m' : ℕ) : Bool :=
  (List.range n).all fun i => m'.testBit i == m.testBit (φ i)

/-- The second linear form is the first, with the bundles in other cells and the agents
renumbered. -/
def sameLin (n : ℕ) (φ α : ℕ → ℕ) : Lin → Lin → Bool
  | [], [] => true
  | (k, a, m) :: l, (k', a', m') :: l' =>
    k' == k && a ≤ 2 && a' == α a && sameMask n φ m m' && sameLin n φ α l l'
  | _, _ => false

/-- The second inequality is the first, with the bundles in other cells and the agents
renumbered. -/
def sameLit (n : ℕ) (φ α : ℕ → ℕ) : Lit → Lit → Bool
  | .acc a m, .acc a' m' => a' == α a && a' ≤ 2 && sameMask n φ m m'
  | .less a m, .less a' m' => a' == α a && a' ≤ 2 && sameMask n φ m m'
  | .lin l c r d, .lin l' c' r' d' =>
    c' == c && d' == d && linOK l' c' && linOK r' d' && sameLin n φ α l l' && sameLin n φ α r r'
  | _, _ => false

/-- The second list of inequalities is the first, with the bundles in other cells and the agents
renumbered. -/
def sameLits (n : ℕ) (φ α : ℕ → ℕ) : List Lit → List Lit → Bool
  | [], [] => true
  | e :: l, e' :: l' => sameLit n φ α e e' && sameLits n φ α l l'
  | _, _ => false

section Same

variable {n : ℕ} {φ α : ℕ → ℕ} {cell cell' : ι → ℕ} {u u' : ℕ → ι → ℝ}

theorem bval_eq_of_same (hcell : ∀ t, cell' t < n) (hφ : ∀ t, cell t = φ (cell' t)) {a a' m m' : ℕ}
    (hu : u' a' = u a) (h : sameMask n φ m m' = true) : bval cell' u' a' m' = bval cell u a m := by
  unfold bval
  refine Finset.sum_congr rfl fun t _ => ?_
  have := List.all_eq_true.1 h (cell' t) (List.mem_range.2 (hcell t))
  rw [beq_iff_eq] at this
  rw [this, ← hφ, hu]

theorem linVal_eq_of_same (hcell : ∀ t, cell' t < n) (hφ : ∀ t, cell t = φ (cell' t))
    (hu : ∀ a ≤ 2, u' (α a) = u a) {l l' : Lin} (h : sameLin n φ α l l' = true) (c : ℕ) :
    linVal cell' u' l' c = linVal cell u l c := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons p' l' => simp [sameLin] at h
  | cons p l ih =>
    cases l' with
    | nil => simp [sameLin] at h
    | cons p' l' =>
      obtain ⟨k, a, m⟩ := p
      obtain ⟨k', a', m'⟩ := p'
      simp only [sameLin, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨rfl, ha⟩, rfl⟩, hm⟩, hl⟩ := h
      simp only [linVal]
      rw [ih hl, bval_eq_of_same hcell hφ (hu a ha) hm]

theorem holds_of_sameLit (hcell : ∀ t, cell' t < n) (hφ : ∀ t, cell t = φ (cell' t))
    (hu : ∀ a ≤ 2, u' (α a) = u a) {e e' : Lit} (h : sameLit n φ α e e' = true)
    (he : e.Holds cell u) : e'.Holds cell' u' := by
  cases e <;> cases e' <;> simp only [sameLit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.false_eq_true] at h
  · obtain ⟨⟨rfl, ha⟩, hm⟩ := h
    exact ⟨ha, by rw [bval_eq_of_same hcell hφ (hu _ he.1) hm]; exact he.2⟩
  · obtain ⟨⟨rfl, ha⟩, hm⟩ := h
    exact ⟨ha, by rw [bval_eq_of_same hcell hφ (hu _ he.1) hm]; exact he.2⟩
  · obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
    refine ⟨h1, h2, ?_⟩
    rw [linVal_eq_of_same hcell hφ hu h3, linVal_eq_of_same hcell hφ hu h4]
    exact he.2.2

theorem holds_of_sameLits (hcell : ∀ t, cell' t < n) (hφ : ∀ t, cell t = φ (cell' t))
    (hu : ∀ a ≤ 2, u' (α a) = u a) {l l' : List Lit} (h : sameLits n φ α l l' = true)
    (hl : ∀ e ∈ l, e.Holds cell u) : ∀ e ∈ l', e.Holds cell' u' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simp
    | cons e' l' => simp [sameLits] at h
  | cons e l ih =>
    cases l' with
    | nil => simp [sameLits] at h
    | cons e' l' =>
      simp only [sameLits, Bool.and_eq_true] at h
      simp only [List.mem_cons, forall_eq_or_imp] at hl ⊢
      exact ⟨holds_of_sameLit hcell hφ hu h.1 hl.1, ih h.2 hl.2⟩

end Same

/-- The number of the bundle with `1` and `2` exchanged, if `z` is `true`. -/
def labNat (z : Bool) (i : ℕ) : ℕ := if z then (if i = 1 then 2 else if i = 2 then 1 else i) else i

theorem val_lab (z : Bool) (i : Fin 3) : (lab z i).val = labNat z i.val := by
  revert z i
  decide

/-- The bundle of the agent `k` that holds the cell `i` of the three partitions. -/
def coord (k i : ℕ) : ℕ := if k = 0 then i / 9 else if k = 1 then i / 3 % 3 else i % 3

omit [Fintype ι] in
theorem coord_cell27 (k : Fin 3) (t : ι) : coord k.val (cell27 P t) = (P k t).val := by
  unfold coord cell27
  fin_cases k <;> simp <;> omega

/-- A pattern in the view of two agents, in the cells of the three partitions. -/
theorem View.holds27 {l l' : List Lit} {r c : Fin 3} {x y : Bool} (hrc : r ≠ c)
    (h : View w P l r c x y)
    (hs : sameLits 27 (fun i => 3 * labNat x (coord r.val i) + labNat y (coord c.val i))
      (fun a => (role r c a).val) l l' = true) :
    ∀ e ∈ l', e.Holds (cell27 P) fun a => w (role 0 1 a) := by
  refine holds_of_sameLits cell27_lt (fun t => ?_) (fun a ha => ?_) hs h
  · simp only [cell9, coord_cell27, val_lab]
  · congr 1
    clear h hs
    interval_cases a <;> (revert hrc r c; decide)

/-- A pattern in the view of `r` and `c`, in the view of `r` and `c` with other bundles exchanged,
or of `c` and `r`. -/
theorem view_of_same {l l' : List Lit} {r c : Fin 3} {x y x' y' : Bool}
    (h : View w P l r c x y)
    (hs : sameLits 9 (fun i => 3 * labNat (x ^^ x') (i / 3) + labNat (y ^^ y') (i % 3))
      id l l' = true) : View w P l' r c x' y' := by
  refine holds_of_sameLits (fun t => cell9_lt ..) (fun t => ?_) (fun _ _ => rfl) hs h
  have hl (x x' : Bool) (i : Fin 3) : (lab x i).val = labNat (x ^^ x') (lab x' i).val := by
    revert x x' i
    decide
  have h1 : cell9 P r c x' y' t / 3 = (lab x' (P r t)).val := by
    unfold cell9
    omega
  have h2 : cell9 P r c x' y' t % 3 = (lab y' (P c t)).val := by
    unfold cell9
    omega
  rw [h1, h2, ← hl, ← hl, cell9]

theorem view_of_same_swap {l l' : List Lit} {r c : Fin 3} {x y x' y' : Bool}
    (h : View w P l r c x y)
    (hs : sameLits 9 (fun i => 3 * labNat (x ^^ x') (i % 3) + labNat (y ^^ y') (i / 3))
      (fun a => if a = 0 then 1 else if a = 1 then 0 else a) l l' = true) :
    View w P l' c r y' x' := by
  refine holds_of_sameLits (fun t => cell9_lt ..) (fun t => ?_) (fun a ha => ?_) hs h
  · have hl (x x' : Bool) (i : Fin 3) : (lab x i).val = labNat (x ^^ x') (lab x' i).val := by
      revert x x' i
      decide
    have h1 : cell9 P c r y' x' t / 3 = (lab y' (P c t)).val := by
      unfold cell9
      omega
    have h2 : cell9 P c r y' x' t % 3 = (lab x' (P r t)).val := by
      unfold cell9
      omega
    rw [h1, h2, ← hl, ← hl, cell9]
  · interval_cases a <;> simp [role, add_comm]

end LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over25
