module

public import Mathlib

/-!
# Case trees for three agents, checked by the kernel

Finitely many items lie in `n` cells, and three agents, `0`, `1` and `2`, value them. A bundle of
cells is a natural number `m` whose binary digit `i` says whether it holds the cell `i`;
`bval cell w a m` is its value to the agent `a`.

`Tree.check` verifies a case tree which shows that some inequalities between values of bundles are
inconsistent with the fact that no allocation of the cells gives each agent at least `rho`, or
that they leave only some listed cases open. Its nodes

* distinguish whether a bundle is worth less than `rho` to an agent (`Tree.split`);
* use that two agents can be given disjoint bundles worth `rho` to them, so that the remaining
  cells are worth less than `rho` to the third (`Tree.cut`);
* combine the inequalities collected on the way to the node to a contradiction, with multipliers
  (`Tree.leaf`);
* find that all the inequalities of one of the listed cases hold (`Tree.opened`).

To be quick in the kernel, whose arithmetic on natural numbers is fast, a linear form with
coefficients in `ℕ` on the values of the cells is one natural number, whose digits in base `2 ^ 64`
are the coefficients, and the functions below call the operations on `ℕ` by their names.
-/

@[expose] public section

namespace LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over25

/-! ## The check -/

/-- The threshold: what an agent accepts, where the maximin share of every agent is `25`. -/
def rho : ℕ := 24

/-- A linear form: its terms `(k, a, m)` stand for `k` times the value of the bundle `m` to the
agent `a`. -/
abbrev Lin : Type := List (ℕ × ℕ × ℕ)

/-- An inequality between values of bundles. -/
inductive Lit where
  /-- The agent `a` accepts the bundle `m`: it is worth at least `rho`. -/
  | acc (a m : ℕ)
  /-- The agent `a` does not accept the bundle `m`: it is worth less than `rho`. -/
  | less (a m : ℕ)
  /-- The linear form `l` plus `c` is at most the linear form `r` plus `d`. -/
  | lin (l : Lin) (c : ℕ) (r : Lin) (d : ℕ)

/-- The number whose digit `i` in base `2 ^ 64` is the binary digit `i` of `m`, for `i < n`. -/
def spread : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => Nat.add (Nat.mod m 2) (Nat.mul 18446744073709551616 (spread n (Nat.div m 2)))

/-- The value of the bundle `m` to the agent `a`, as a linear form. -/
def packMask (n a m : ℕ) : ℕ := Nat.mul (spread n m) (Nat.pow 18446744073709551616 (Nat.mul n a))

/-- The constant `c`, as a linear form: one more digit stands for `1`. -/
def packConst (n c : ℕ) : ℕ := Nat.mul c (Nat.pow 18446744073709551616 (Nat.mul n 3))

/-- A linear form plus a constant. -/
def packLin (n : ℕ) : Lin → ℕ → ℕ
  | [], c => packConst n c
  | (k, a, m) :: l, c => Nat.add (Nat.mul k (packMask n a m)) (packLin n l c)

/-- The smaller side of an inequality. -/
def Lit.left (n : ℕ) : Lit → ℕ
  | .acc _ _ => packConst n rho
  | .less a m => packMask n a m
  | .lin l c _ _ => packLin n l c

/-- The larger side of an inequality. -/
def Lit.right (n : ℕ) : Lit → ℕ
  | .acc a m => packMask n a m
  | .less _ _ => packConst n rho
  | .lin _ _ r d => packLin n r d

/-- Whether the inequality is strict. -/
def Lit.strict : Lit → Bool
  | .less _ _ => true
  | _ => false

/-- Whether two inequalities are the same, for inequalities about one bundle. -/
def Lit.same : Lit → Lit → Bool
  | .acc a m, .acc b k => and (Nat.beq m k) (Nat.beq a b)
  | .less a m, .less b k => and (Nat.beq m k) (Nat.beq a b)
  | _, _ => false

/-- Each of the last `k` digits of `R` is at most that of `L`. -/
def digitsLE : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, L, R => and (Nat.ble (Nat.mod R 18446744073709551616) (Nat.mod L 18446744073709551616))
      (digitsLE k (Nat.div L 18446744073709551616) (Nat.div R 18446744073709551616))

/-- The entry `i` of a list. -/
def nth {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | x :: l, i => match i with
    | 0 => some x
    | i + 1 => nth l i

/-- The inequality `i` of the path, the last one first, or the inequality `i - 512` of the base,
which is cut into lists of sixteen. -/
def look (base : List (List Lit)) (path : List Lit) (i : ℕ) : Option Lit :=
  match Nat.ble 512 i with
  | false => nth path i
  | true => match nth base (Nat.div (Nat.sub i 512) 16) with
    | none => none
    | some l => nth l (Nat.mod i 16)

/-- Adds multiples of inequalities, given by the digits of `code` in base `2 ^ 40`, to the
inequality `L ≤ R`, and returns whether the sum is absurd. The number `s` is the sum of the
multipliers so far, and `b` says whether `L ≤ R` is strict. -/
def leafCheck (n : ℕ) (base : List (List Lit)) (path : List Lit) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, _, _, _, _ => false
  | k + 1, code, L, R, s, b =>
    match code with
    | 0 => and b (and (Nat.ble s 1000000000000000) (digitsLE (Nat.succ (Nat.mul n 3)) L R))
    | _ + 1 =>
      match look base path (Nat.mod code 1024) with
      | none => false
      | some f =>
        leafCheck n base path k (Nat.div code 1099511627776)
          (Nat.add L (Nat.mul (Nat.mod (Nat.div code 1024) 1073741824) (f.left n)))
          (Nat.add R (Nat.mul (Nat.mod (Nat.div code 1024) 1073741824) (f.right n)))
          (Nat.add s (Nat.mod (Nat.div code 1024) 1073741824))
          (or b (and f.strict (Nat.ble 1 (Nat.mod (Nat.div code 1024) 1073741824))))

/-- A case tree, as the module docstring describes it. -/
inductive Tree where
  /-- A contradiction: multiples of inequalities whose sum is absurd. -/
  | leaf (code : ℕ)
  /-- Either the agent `a` does not accept the bundle `m`, or she does. -/
  | split (a m : ℕ) (l r : Tree)
  /-- The entries `i` and `j` say that two agents accept disjoint bundles, so the third agent does
  not accept the remaining cells. -/
  | cut (i j : ℕ) (t : Tree)
  /-- The case `k` of the list is met. -/
  | opened (k : ℕ)

/-- Whether the tree is right, where `path` and `base` hold the inequalities that are known. -/
def Tree.check (n : ℕ) (base opens : List (List Lit)) : Tree → List Lit → Bool
  | .leaf code, path => leafCheck n base path 200 code 0 0 0 false
  | .split a m l r, path => and (Nat.ble a 2) (and (l.check n base opens (.less a m :: path))
      (r.check n base opens (.acc a m :: path)))
  | .cut i j t, path =>
    match look base path i, look base path j with
    | some (.acc a m), some (.acc b k) =>
      and (and (not (Nat.beq a b)) (Nat.beq (Nat.land m k) 0))
        (t.check n base opens (.less (Nat.sub 3 (Nat.add a b))
          (Nat.xor (Nat.sub (Nat.pow 2 n) 1) (Nat.lor m k)) :: path))
    | _, _ => false
  | .opened k, path =>
    match nth opens k with
    | none => false
    | some l => l.all fun e => or (path.any e.same) (base.any fun c => c.any e.same)

/-! ## Values -/

section Values

variable {ι : Type} [Fintype ι] (cell : ι → ℕ) (w : ℕ → ι → ℝ)

/-- The value to the agent `a` of the items in the cells of the bundle `m`. -/
noncomputable def bval (a m : ℕ) : ℝ := ∑ t, if m.testBit (cell t) then w a t else 0

/-- The value of a linear form plus a constant. -/
noncomputable def linVal : Lin → ℕ → ℝ
  | [], c => c
  | (k, a, m) :: l, c => k * bval cell w a m + linVal l c

/-- The sum of the coefficients of a linear form plus a constant. -/
def linSize : Lin → ℕ → ℕ
  | [], c => c
  | (k, _, _) :: l, c => k + linSize l c

/-- The linear form is about the agents `0`, `1` and `2` and has small coefficients. -/
def linOK (l : Lin) (c : ℕ) : Bool := (l.all fun p => p.2.1 ≤ 2) && linSize l c ≤ 4096

/-- The inequality holds. -/
def Lit.Holds : Lit → Prop
  | .acc a m => a ≤ 2 ∧ (rho : ℝ) ≤ bval cell w a m
  | .less a m => a ≤ 2 ∧ bval cell w a m < rho
  | .lin l c r d => linOK l c = true ∧ linOK r d = true ∧ linVal cell w l c ≤ linVal cell w r d

end Values

/-! ## Linear forms as natural numbers -/

/-- `L` stands for a linear form with `D` coefficients, all at most `K`, whose value at `z` is
`v`. -/
def Rep (z : ℕ → ℝ) (D K L : ℕ) (v : ℝ) : Prop :=
  ∃ c : ℕ → ℕ, (∀ i, c i ≤ K) ∧ L = ∑ i ∈ Finset.range D, c i * 18446744073709551616 ^ i ∧
    v = ∑ i ∈ Finset.range D, (c i : ℝ) * z i

theorem Rep.add {z : ℕ → ℝ} {D K₁ K₂ L₁ L₂ : ℕ} {v₁ v₂ : ℝ} (h₁ : Rep z D K₁ L₁ v₁)
    (h₂ : Rep z D K₂ L₂ v₂) : Rep z D (K₁ + K₂) (L₁ + L₂) (v₁ + v₂) := by
  obtain ⟨c, hc, rfl, rfl⟩ := h₁
  obtain ⟨d, hd, rfl, rfl⟩ := h₂
  refine ⟨fun i => c i + d i, fun i => add_le_add (hc i) (hd i), ?_, ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
  · push_cast
    simp only [add_mul, Finset.sum_add_distrib]

theorem Rep.smul {z : ℕ → ℝ} {D K L : ℕ} {v : ℝ} (k : ℕ) (h : Rep z D K L v) :
    Rep z D (k * K) (k * L) (k * v) := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  refine ⟨fun i => k * c i, fun i => Nat.mul_le_mul_left k (hc i), ?_, ?_⟩
  · simp only [mul_assoc, Finset.mul_sum]
  · push_cast
    simp only [mul_assoc, Finset.mul_sum]

theorem Rep.mono {z : ℕ → ℝ} {D K K' L : ℕ} {v : ℝ} (hK : K ≤ K') (h : Rep z D K L v) :
    Rep z D K' L v := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, fun i => (hc i).trans hK, h⟩

theorem rep_zero (z : ℕ → ℝ) (D : ℕ) : Rep z D 0 0 0 :=
  ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp⟩

theorem sum_digitsLE (D : ℕ) (c d : ℕ → ℕ) (z : ℕ → ℝ) (hc : ∀ i, c i < 18446744073709551616)
    (hd : ∀ i, d i < 18446744073709551616) (hz : ∀ i, 0 ≤ z i)
    (h : digitsLE D (∑ i ∈ Finset.range D, c i * 18446744073709551616 ^ i)
      (∑ i ∈ Finset.range D, d i * 18446744073709551616 ^ i) = true) :
    ∑ i ∈ Finset.range D, (d i : ℝ) * z i ≤ ∑ i ∈ Finset.range D, (c i : ℝ) * z i := by
  induction D generalizing c d z with
  | zero => simp
  | succ D ih =>
    have split (e : ℕ → ℕ) : ∑ i ∈ Finset.range (D + 1), e i * 18446744073709551616 ^ i =
        e 0 + 18446744073709551616 * ∑ i ∈ Finset.range D, e (i + 1) * 18446744073709551616 ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      ring
    have hmod (e : ℕ → ℕ) (he : ∀ i, e i < 18446744073709551616) (S : ℕ) :
        (e 0 + 18446744073709551616 * S) % 18446744073709551616 = e 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (he 0)]
    have hdiv (e : ℕ → ℕ) (he : ∀ i, e i < 18446744073709551616) (S : ℕ) :
        (e 0 + 18446744073709551616 * S) / 18446744073709551616 = S := by
      rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (he 0), zero_add]
    rw [split c, split d] at h
    change (Nat.ble ((d 0 + _) % 18446744073709551616) ((c 0 + _) % 18446744073709551616) &&
      digitsLE D ((c 0 + _) / 18446744073709551616) ((d 0 + _) / 18446744073709551616)) = true at h
    rw [hmod c hc, hmod d hd, hdiv c hc, hdiv d hd, Bool.and_eq_true, Nat.ble_eq] at h
    have := ih (fun i => c (i + 1)) (fun i => d (i + 1)) (fun i => z (i + 1)) (fun i => hc _)
      (fun i => hd _) (fun i => hz _) h.2
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    exact add_le_add this (mul_le_mul_of_nonneg_right (by exact_mod_cast h.1) (hz 0))

theorem Rep.le {z : ℕ → ℝ} {D K L R : ℕ} {u v : ℝ} (hz : ∀ i, 0 ≤ z i) (hK : K < 18446744073709551616)
    (hL : Rep z D K L u) (hR : Rep z D K R v) (h : digitsLE D L R = true) : v ≤ u := by
  obtain ⟨c, hc, rfl, rfl⟩ := hL
  obtain ⟨d, hd, rfl, rfl⟩ := hR
  exact sum_digitsLE D c d z (fun i => (hc i).trans_lt hK) (fun i => (hd i).trans_lt hK) hz h

theorem spread_eq (n m : ℕ) : spread n m =
    ∑ i ∈ Finset.range n, (if m.testBit i then 1 else 0) * 18446744073709551616 ^ i := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    change m % 2 + 18446744073709551616 * spread n (m / 2) = _
    rw [ih, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_succ]
      ring
    · rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

/-- A sum whose terms vanish outside a block of indices. -/
theorem sum_block {M : Type} [AddCommMonoid M] (f : ℕ → M) (s n D : ℕ) (hD : s + n ≤ D)
    (h1 : ∀ i < s, f i = 0) (h2 : ∀ i, s + n ≤ i → f i = 0) :
    ∑ i ∈ Finset.range D, f i = ∑ i ∈ Finset.range n, f (s + i) := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive f (Nat.zero_le s) (by omega : s ≤ D),
    ← Finset.sum_Ico_consecutive f (by omega : s ≤ s + n) hD,
    Finset.sum_eq_zero (s := Finset.Ico 0 s) fun i hi => h1 i (Finset.mem_Ico.1 hi).2,
    Finset.sum_eq_zero (s := Finset.Ico (s + n) D) fun i hi => h2 i (Finset.mem_Ico.1 hi).1,
    Finset.sum_Ico_eq_sum_range, zero_add, add_zero, Nat.add_sub_cancel_left,
    Finset.range_eq_Ico]

section Values

variable {ι : Type} [Fintype ι] {cell : ι → ℕ} {w : ℕ → ι → ℝ} {n : ℕ}

/-- The values of the cells to the three agents, and then `1`. -/
noncomputable def vals (n : ℕ) (cell : ι → ℕ) (w : ℕ → ι → ℝ) (i : ℕ) : ℝ :=
  if i < n * 3 then ∑ t, if cell t = i % n then w (i / n) t else 0 else 1

theorem vals_nonneg (hw : ∀ a t, 0 ≤ w a t) (i : ℕ) : 0 ≤ vals n cell w i := by
  unfold vals
  split_ifs
  · refine Finset.sum_nonneg fun t _ => ?_
    split_ifs
    exacts [hw _ _, le_rfl]
  · exact zero_le_one

theorem rep_mask (hcell : ∀ t, cell t < n) {a : ℕ} (ha : a ≤ 2) (m : ℕ) :
    Rep (vals n cell w) (n * 3 + 1) 1 (packMask n a m) (bval cell w a m) := by
  have hna : n * a + n ≤ n * 3 := by nlinarith
  refine ⟨fun i => if n * a ≤ i ∧ i < n * a + n ∧ m.testBit (i - n * a) = true then 1 else 0,
    fun i => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp
  · rw [sum_block _ (n * a) n _ (by omega)]
    · change spread n m * 18446744073709551616 ^ (n * a) = _
      rw [spread_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      simp only [Nat.le_add_right, add_lt_add_iff_left, this, Nat.add_sub_cancel_left, true_and]
      ring
    · intro i hi
      dsimp only
      rw [ite_eq_right (by omega), zero_mul]
    · intro i hi
      dsimp only
      rw [ite_eq_right (by omega), zero_mul]
  · rw [sum_block _ (n * a) n _ (by omega)]
    · have key : ∀ i ∈ Finset.range n, (((if n * a ≤ n * a + i ∧ n * a + i < n * a + n ∧
          m.testBit (n * a + i - n * a) = true then 1 else 0 : ℕ) : ℝ) *
            vals n cell w (n * a + i)) =
          ∑ t, if cell t = i then (if m.testBit (cell t) then w a t else 0) else 0 := by
        intro i hi
        have hi := Finset.mem_range.1 hi
        have hmod : (n * a + i) % n = i := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
        have hdiv : (n * a + i) / n = a := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]
        have hv : vals n cell w (n * a + i) = ∑ t, if cell t = i then w a t else 0 := by
          rw [vals, ite_eq_left (by omega), hmod, hdiv]
        rw [hv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : cell t = i
        · subst ht
          simp [hi]
        · simp [ht]
      rw [Finset.sum_congr rfl key, Finset.sum_comm, bval]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (hcell t))]
    · intro i hi
      dsimp only
      rw [ite_eq_right (by omega), Nat.cast_zero, zero_mul]
    · intro i hi
      dsimp only
      rw [ite_eq_right (by omega), Nat.cast_zero, zero_mul]

theorem rep_const (c : ℕ) : Rep (vals n cell w) (n * 3 + 1) c (packConst n c) c := by
  refine ⟨fun i => if i = n * 3 then c else 0, fun i => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp
  · change c * 18446744073709551616 ^ (n * 3) = _
    simp
  · rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => ?_]
    · simp [vals]
    · simp [(Finset.mem_range.1 hi).ne]

theorem rep_lin (hcell : ∀ t, cell t < n) (l : Lin) (c : ℕ)
    (hl : (l.all fun p => p.2.1 ≤ 2) = true) :
    Rep (vals n cell w) (n * 3 + 1) (linSize l c) (packLin n l c) (linVal cell w l c) := by
  induction l with
  | nil => exact rep_const c
  | cons p l ih =>
    obtain ⟨k, a, m⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    have := ((rep_mask (w := w) hcell hl.1 m).smul k).add (ih hl.2)
    rwa [mul_one] at this

theorem Lit.Holds.rep (hcell : ∀ t, cell t < n) {f : Lit} (hf : f.Holds cell w) :
    ∃ u v, Rep (vals n cell w) (n * 3 + 1) 4096 (f.left n) u ∧
      Rep (vals n cell w) (n * 3 + 1) 4096 (f.right n) v ∧ u ≤ v ∧ (f.strict = true → u < v) := by
  cases f with
  | acc a m =>
    exact ⟨_, _, (rep_const rho).mono (by norm_num [rho]), (rep_mask hcell hf.1 m).mono (by norm_num),
      hf.2, fun h => by simp [Lit.strict] at h⟩
  | less a m =>
    exact ⟨_, _, (rep_mask hcell hf.1 m).mono (by norm_num), (rep_const rho).mono (by norm_num [rho]),
      hf.2.le, fun _ => hf.2⟩
  | lin l c r d =>
    obtain ⟨h1, h2, h3⟩ := hf
    simp only [linOK, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    exact ⟨_, _, (rep_lin hcell l c h1.1).mono h1.2, (rep_lin hcell r d h2.1).mono h2.2, h3,
      fun h => by simp [Lit.strict] at h⟩

/-! ## Soundness -/

theorem mem_of_nth {α : Type} {l : List α} {i : ℕ} {x : α} (h : nth l i = some x) : x ∈ l := by
  induction l generalizing i with
  | nil => simp [nth] at h
  | cons y l ih =>
    cases i with
    | zero =>
      simp only [nth, Option.some.injEq] at h
      simp [h]
    | succ i => exact List.mem_cons_of_mem _ (ih h)

theorem holds_of_look {base : List (List Lit)} {path : List Lit} {i : ℕ} {f : Lit}
    (hbase : ∀ l ∈ base, ∀ f ∈ l, f.Holds cell w) (hpath : ∀ f ∈ path, f.Holds cell w)
    (h : look base path i = some f) : f.Holds cell w := by
  unfold look at h
  split at h
  · exact hpath f (mem_of_nth h)
  · split at h
    · simp at h
    · next l hl => exact hbase l (mem_of_nth hl) f (mem_of_nth h)

theorem leafCheck_sound (hcell : ∀ t, cell t < n) (hw : ∀ a t, 0 ≤ w a t)
    {base : List (List Lit)} {path : List Lit}
    (hbase : ∀ l ∈ base, ∀ f ∈ l, f.Holds cell w) (hpath : ∀ f ∈ path, f.Holds cell w)
    (k code L R s : ℕ) (b : Bool) (u v : ℝ)
    (hL : Rep (vals n cell w) (n * 3 + 1) (s * 4096) L u)
    (hR : Rep (vals n cell w) (n * 3 + 1) (s * 4096) R v) (huv : u ≤ v)
    (hb : b = true → u < v) : leafCheck n base path k code L R s b = false := by
  induction k generalizing code L R s b u v with
  | zero => rfl
  | succ k ih =>
    unfold leafCheck
    split
    · by_contra h
      simp only [Bool.not_eq_false, Bool.and_eq_true, Nat.ble_eq] at h
      exact absurd (hb h.1) (not_lt.2 (hL.le (vals_nonneg hw) (by omega) hR h.2.2))
    · split
      · rfl
      · next f hf =>
        obtain ⟨u', v', hu', hv', hle, hlt⟩ :=
          (holds_of_look hbase hpath hf).rep hcell
        generalize Nat.mod (Nat.div _ 1024) 1073741824 = q
        have e : (s + q) * 4096 = s * 4096 + q * 4096 := add_mul _ _ _
        refine ih _ _ _ _ _ (u + q * u') (v + q * v') ?_ ?_ ?_ ?_
        · change Rep _ _ ((s + q) * 4096) _ _
          rw [e]
          exact hL.add (hu'.smul q)
        · change Rep _ _ ((s + q) * 4096) _ _
          rw [e]
          exact hR.add (hv'.smul q)
        · exact add_le_add huv (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg q))
        · intro h
          simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
          rcases h with h | ⟨h, hq⟩
          · exact add_lt_add_of_lt_of_le (hb h)
              (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg q))
          · exact add_lt_add_of_le_of_lt huv (mul_lt_mul_of_pos_left (hlt h) (by exact_mod_cast hq))

theorem Lit.eq_of_same {e f : Lit} (h : e.same f = true) : e = f := by
  cases e <;> cases f <;> simp_all [Lit.same]

/-- A tree that `Tree.check` accepts proves that one of the cases `opens` holds. -/
theorem Tree.check_sound (hcell : ∀ t, cell t < n) (hw : ∀ a t, 0 ≤ w a t)
    (hcut : ∀ a b : ℕ, a ≤ 2 → b ≤ 2 → a ≠ b → ∀ m k : ℕ, m &&& k = 0 →
      (rho : ℝ) ≤ bval cell w a m → (rho : ℝ) ≤ bval cell w b k →
        bval cell w (3 - (a + b)) ((2 ^ n - 1) ^^^ (m ||| k)) < rho)
    {base opens : List (List Lit)} (hbase : ∀ l ∈ base, ∀ f ∈ l, f.Holds cell w)
    (t : Tree) (path : List Lit) (hpath : ∀ f ∈ path, f.Holds cell w)
    (h : t.check n base opens path = true) : ∃ l ∈ opens, ∀ f ∈ l, f.Holds cell w := by
  induction t generalizing path with
  | leaf code =>
    rw [Tree.check, leafCheck_sound hcell hw hbase hpath 200 code 0 0 0 false 0 0
      (by simpa using rep_zero _ _) (by simpa using rep_zero _ _) le_rfl (by simp)] at h
    simp at h
  | split a m l r ihl ihr =>
    simp only [Tree.check, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨ha, hl, hr⟩ := h
    by_cases hm : bval cell w a m < rho
    · exact ihl _ (by simpa using ⟨⟨ha, hm⟩, hpath⟩) hl
    · exact ihr _ (by simpa using ⟨⟨ha, not_lt.1 hm⟩, hpath⟩) hr
  | cut i j t ih =>
    unfold Tree.check at h
    split at h
    · next a m b k hi hj =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
      have hab : a ≠ b := by
        rintro rfl
        simp at h
      have h1 := holds_of_look hbase hpath hi
      have h2 := holds_of_look hbase hpath hj
      refine ih _ ?_ h.2
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨by change 3 - (a + b) ≤ 2; omega,
        hcut a b h1.1 h2.1 hab m k h.1.2 h1.2 h2.2⟩, hpath⟩
    · simp at h
  | opened k =>
    unfold Tree.check at h
    split at h
    · simp at h
    · next l hl =>
      refine ⟨l, mem_of_nth hl, fun e he => ?_⟩
      have := List.all_eq_true.1 h e he
      rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at this
      rcases this with ⟨f, hf, hs⟩ | ⟨c, hc, hs⟩
      · exact Lit.eq_of_same hs ▸ hpath f hf
      · obtain ⟨f, hf, hs⟩ := List.any_eq_true.1 hs
        exact Lit.eq_of_same hs ▸ hbase c hc f hf

end Values

end LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over25
