module

public import Mathlib

/-!
# Case trees for three agents and nine cells, checked by the kernel

Three agents value the nine cells of a three by three grid. A bundle of cells is a natural number
below `512`, whose binary digit `i` says whether it holds the cell `i`; the cell in the row `r` and
the column `c` is `3 * r + c`.

`Tree.check` verifies a case tree which shows that some linear inequalities on the values are
inconsistent with the fact that no allocation of the cells gives each of the three agents at least
`rho`. Its nodes

* distinguish whether a bundle is worth less than `rho` to an agent (`Tree.split`);
* use that two agents can be given disjoint bundles worth `rho` to them, so that the remaining
  cells are worth less than `rho` to the third (`Tree.cut`);
* combine the inequalities collected on the way to the node to a contradiction, with multipliers
  (`Tree.leaf`).

`Tree.check_sound` says that a tree which `check` accepts proves the inconsistency.
-/

@[expose] public section

namespace LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over22

/-! ## Linear forms as lists of integers -/

/-- The linear form with the integer coefficients `cs` at the point `xs`. -/
noncomputable def dot : List ℤ → List ℝ → ℝ
  | c :: cs, x :: xs => c * x + dot cs xs
  | _, _ => 0

/-- `k * us + vs`, where the shorter list is continued with zeros. -/
def addMul (k : ℤ) : List ℤ → List ℤ → List ℤ
  | [], vs => vs
  | u :: us, [] => (k * u) :: addMul k us []
  | u :: us, v :: vs => (k * u + v) :: addMul k us vs

theorem dot_nil (xs : List ℝ) : dot [] xs = 0 := by
  cases xs <;> rfl

theorem dot_addMul (k : ℤ) (us vs : List ℤ) (xs : List ℝ) :
    dot (addMul k us vs) xs = k * dot us xs + dot vs xs := by
  induction us generalizing vs xs with
  | nil => simp [addMul, dot_nil]
  | cons u us ih =>
    cases vs with
    | nil =>
      cases xs with
      | nil => simp [addMul, dot]
      | cons x xs =>
        simp only [addMul, dot, ih]
        push_cast
        ring
    | cons v vs =>
      cases xs with
      | nil => simp [addMul, dot]
      | cons x xs =>
        simp only [addMul, dot, ih]
        push_cast
        ring

theorem dot_nonpos {cs : List ℤ} (hc : ∀ c ∈ cs, c ≤ 0) {xs : List ℝ} (hx : ∀ x ∈ xs, 0 ≤ x) :
    dot cs xs ≤ 0 := by
  induction cs generalizing xs with
  | nil => exact (dot_nil xs).le
  | cons c cs ih =>
    cases xs with
    | nil => exact le_rfl
    | cons x xs =>
      have hcx : (c : ℝ) * x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc c (by simp)) (hx x (by simp))
      have := ih (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) fun x' hx' =>
        hx x' (List.mem_cons_of_mem _ hx')
      simp only [dot]
      linarith

/-- The linear inequality `coef · x ≥ bound`, or `coef · x > bound` if it is `strict`. -/
structure Fact where
  /-- The coefficients, of the cells of the agent `0`, then `1`, then `2`. -/
  coef : List ℤ
  /-- The lower bound. -/
  bound : ℤ
  /-- Whether the inequality is strict. -/
  strict : Bool

/-- The inequality holds at the point `xs`. -/
def Fact.Holds (f : Fact) (xs : List ℝ) : Prop :=
  (f.bound : ℝ) ≤ dot f.coef xs ∧ (f.strict = true → (f.bound : ℝ) < dot f.coef xs)

/-- Adds the multiples `l` of the inequalities `ctx`, each given by its position and its
multiplier, to the inequality with the coefficients `v`, the bound `b` and the strictness `s`.
Returns whether the sum is a contradiction at every nonnegative point. -/
def contradicts (ctx : List Fact) : List (ℕ × ℕ) → List ℤ → ℤ → Bool → Bool
  | [], v, b, s => v.all (fun c => decide (c ≤ 0)) && (decide (0 < b) || (decide (0 ≤ b) && s))
  | (i, m) :: l, v, b, s =>
    match ctx[i]? with
    | none => contradicts ctx l v b s
    | some f =>
      contradicts ctx l (addMul m f.coef v) (m * f.bound + b) (s || (f.strict && decide (0 < m)))

theorem contradicts_sound {ctx : List Fact} {xs : List ℝ} (hx : ∀ x ∈ xs, 0 ≤ x)
    (hctx : ∀ f ∈ ctx, f.Holds xs) (l : List (ℕ × ℕ)) (v : List ℤ) (b : ℤ) (s : Bool)
    (hv : Fact.Holds ⟨v, b, s⟩ xs) : contradicts ctx l v b s = false := by
  induction l generalizing v b s with
  | nil =>
    by_contra h
    simp only [contradicts, Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, Bool.or_eq_true] at h
    have h0 := dot_nonpos h.1 hx
    obtain ⟨hb, hs⟩ := hv
    simp only at hb hs
    rcases h.2 with h1 | ⟨h1, h2⟩
    · have : (0 : ℝ) < b := by exact_mod_cast h1
      linarith
    · have : (0 : ℝ) ≤ b := by exact_mod_cast h1
      have := hs h2
      linarith
  | cons p l ih =>
    obtain ⟨i, m⟩ := p
    simp only [contradicts]
    cases hf : ctx[i]? with
    | none => exact ih v b s hv
    | some f =>
      obtain ⟨hf1, hf2⟩ := hctx f (List.mem_of_getElem? hf)
      obtain ⟨hv1, hv2⟩ := hv
      simp only at hv1 hv2
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hmul := mul_le_mul_of_nonneg_left hf1 hm
      refine ih _ _ _ ⟨?_, fun hs => ?_⟩
      · simp only [dot_addMul]
        push_cast
        linarith
      · simp only [dot_addMul]
        push_cast
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
        rcases hs with hs | ⟨hs, hm0⟩
        · have := hv2 hs
          linarith
        · have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
          have := mul_lt_mul_of_pos_left (hf2 hs) hm0'
          linarith

/-! ## Values of bundles -/

/-- The value to the agent `a` of the bundle `m`, where `x a i` is the value of the cell `i`. -/
noncomputable def bundleVal (x : Fin 3 → ℕ → ℝ) (a : Fin 3) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 9, if m.testBit i then x a i else 0

/-- The values of the cells, in the order of the coefficients of a `Fact`. -/
def values (x : Fin 3 → ℕ → ℝ) : List ℝ :=
  [x 0 0, x 0 1, x 0 2, x 0 3, x 0 4, x 0 5, x 0 6, x 0 7, x 0 8,
    x 1 0, x 1 1, x 1 2, x 1 3, x 1 4, x 1 5, x 1 6, x 1 7, x 1 8,
    x 2 0, x 2 1, x 2 2, x 2 3, x 2 4, x 2 5, x 2 6, x 2 7, x 2 8]

/-- The coefficient of the cell `i` in `s` times the value of the bundle `m`. -/
def bitCoef (m : ℕ) (s : ℤ) (i : ℕ) : ℤ := if m.testBit i then s else 0

/-- The coefficients of `s` times the value of the bundle `m`, for one agent. -/
def bitCoefs (m : ℕ) (s : ℤ) : List ℤ :=
  [bitCoef m s 0, bitCoef m s 1, bitCoef m s 2, bitCoef m s 3, bitCoef m s 4, bitCoef m s 5,
    bitCoef m s 6, bitCoef m s 7, bitCoef m s 8]

/-- The coefficients of `s` times the value of the bundle `m` to the agent `a`. -/
def coefs (a : Fin 3) (m : ℕ) (s : ℤ) : List ℤ :=
  match a with
  | 0 => bitCoefs m s
  | 1 => [0, 0, 0, 0, 0, 0, 0, 0, 0] ++ bitCoefs m s
  | 2 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ bitCoefs m s

theorem bitCoef_mul (m : ℕ) (s : ℤ) (i : ℕ) (y : ℝ) :
    (bitCoef m s i : ℝ) * y = s * if m.testBit i then y else 0 := by
  unfold bitCoef
  split <;> simp

theorem dot_coefs (x : Fin 3 → ℕ → ℝ) (a : Fin 3) (m : ℕ) (s : ℤ) :
    dot (coefs a m s) (values x) = s * bundleVal x a m := by
  fin_cases a <;>
  · simp only [coefs, bitCoefs, values, dot, bundleVal, List.cons_append, List.nil_append,
      bitCoef_mul, Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_zero, zero_mul, zero_add]
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    ring

/-- The bundle `m` is worth at least `b` to the agent `a`. -/
def atLeast (a : Fin 3) (m : ℕ) (b : ℤ) : Fact := ⟨coefs a m 1, b, false⟩

/-- The bundle `m` is worth at most `b` to the agent `a`. -/
def atMost (a : Fin 3) (m : ℕ) (b : ℤ) : Fact := ⟨coefs a m (-1), -b, false⟩

/-- The bundle `m` is worth less than `b` to the agent `a`. -/
def lessThan (a : Fin 3) (m : ℕ) (b : ℤ) : Fact := ⟨coefs a m (-1), -b, true⟩

theorem atLeast_holds {x : Fin 3 → ℕ → ℝ} {a : Fin 3} {m : ℕ} {b : ℤ}
    (h : (b : ℝ) ≤ bundleVal x a m) : (atLeast a m b).Holds (values x) := by
  refine ⟨?_, fun hs => by simp [atLeast] at hs⟩
  simpa [atLeast, dot_coefs] using h

theorem atMost_holds {x : Fin 3 → ℕ → ℝ} {a : Fin 3} {m : ℕ} {b : ℤ}
    (h : bundleVal x a m ≤ b) : (atMost a m b).Holds (values x) := by
  refine ⟨?_, fun hs => by simp [atMost] at hs⟩
  simpa [atMost, dot_coefs] using h

theorem lessThan_holds {x : Fin 3 → ℕ → ℝ} {a : Fin 3} {m : ℕ} {b : ℤ}
    (h : bundleVal x a m < b) : (lessThan a m b).Holds (values x) := by
  have : (lessThan a m b).bound < dot (lessThan a m b).coef (values x) := by
    simpa [lessThan, dot_coefs] using h
  exact ⟨this.le, fun _ => this⟩

/-! ## Case trees -/

/-- A case tree, as the module docstring describes it. -/
inductive Tree where
  /-- A contradiction: multiples of the inequalities collected, the last of them first, whose sum
  is absurd. -/
  | leaf (l : List (ℕ × ℕ))
  /-- Either the bundle `m` is worth less than `rho` to the agent `a`, or it is not. -/
  | split (a : Fin 3) (m : ℕ) (less notLess : Tree)
  /-- The agents `a` and `b` accept the disjoint bundles `m` and `n`, so the remaining cells are
  worth less than `rho` to the agent `c`. -/
  | cut (a : Fin 3) (m : ℕ) (b : Fin 3) (n : ℕ) (c : Fin 3) (t : Tree)

/-- Whether the tree shows a contradiction from the inequalities `ctx`, where `acc` lists agents
and bundles that are worth at least `rho` to them. -/
def Tree.check (rho : ℤ) : Tree → List Fact → List (Fin 3 × ℕ) → Bool
  | .leaf l, ctx, _ => contradicts ctx l [] 0 false
  | .split a m t u, ctx, acc =>
    t.check rho (lessThan a m rho :: ctx) acc &&
      u.check rho (atLeast a m rho :: ctx) ((a, m) :: acc)
  | .cut a m b n c t, ctx, acc =>
    decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) && acc.contains (a, m) &&
      acc.contains (b, n) && decide (m &&& n = 0) &&
      t.check rho (lessThan c (511 ^^^ (m ||| n)) rho :: ctx) acc

theorem Tree.check_sound {rho : ℤ} {x : Fin 3 → ℕ → ℝ} (hx : ∀ y ∈ values x, 0 ≤ y)
    (hcut : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ m n : ℕ, m &&& n = 0 →
      rho ≤ bundleVal x a m → rho ≤ bundleVal x b n →
        bundleVal x c (511 ^^^ (m ||| n)) < rho)
    (t : Tree) (ctx : List Fact) (acc : List (Fin 3 × ℕ)) (hctx : ∀ f ∈ ctx, f.Holds (values x))
    (hacc : ∀ p ∈ acc, (rho : ℝ) ≤ bundleVal x p.1 p.2) : t.check rho ctx acc = false := by
  induction t generalizing ctx acc with
  | leaf l => exact contradicts_sound hx hctx l [] 0 false ⟨by simp [dot_nil], by simp⟩
  | split a m t u iht ihu =>
    by_cases h : bundleVal x a m < rho
    · have := iht (lessThan a m rho :: ctx) acc
        (by simpa using ⟨lessThan_holds h, hctx⟩) hacc
      simp [check, this]
    · have := ihu (atLeast a m rho :: ctx) ((a, m) :: acc)
        (by simpa using ⟨atLeast_holds (not_lt.1 h), hctx⟩)
        (by
          rintro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact not_lt.1 h
          · exact hacc p hp)
      simp [check, this]
  | cut a m b n c t ih =>
    by_contra h
    simp only [check, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
      List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, ham⟩, hbn⟩, hmn⟩, ht⟩ := h
    have hc := hcut a b c hab hac hbc m n hmn (hacc _ ham) (hacc _ hbn)
    rw [ih (lessThan c (511 ^^^ (m ||| n)) rho :: ctx) acc
      (by simpa using ⟨lessThan_holds hc, hctx⟩) hacc] at ht
    exact Bool.false_ne_true ht

end LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over22
