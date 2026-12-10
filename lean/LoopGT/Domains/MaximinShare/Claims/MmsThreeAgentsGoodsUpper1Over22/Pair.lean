module

public import LoopGT.Domains.MaximinShare.Claims.MmsThreeAgentsGoodsUpper1Over22.Tree

/-!
# Two partitions and three agents

The items are cut into nine cells by the partitions of two agents: the rows are the bundles of the
agent `0`, the columns those of the agent `1`, and `V k i j` is the value to the agent `k` of the
cell in the row `i` and the column `j`. `Obstruction V` collects what is known if no allocation of
the cells gives every agent at least `21`, where `22` is the maximin share of every agent: the
agents other than the owner of a partition accept no bundle of it but the first. Its last field
says that the cell in the first row and the first column is worth much to the three agents
together. `not_obstruction` says that this is impossible, by a case tree that the kernel checks.
-/

@[expose] public section

namespace LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over22

/-- Nine cells and three agents without an allocation that gives everyone `21`, and with a valuable
first cell. -/
structure Obstruction (V : Fin 3 → Fin 3 → Fin 3 → ℝ) : Prop where
  /-- The values are nonnegative. -/
  nonneg : ∀ k i j, 0 ≤ V k i j
  /-- The rows are worth `22` to the agent `0`. -/
  row : ∀ i, ∑ j, V 0 i j = 22
  /-- The columns are worth `22` to the agent `1`. -/
  col : ∀ j, ∑ i, V 1 i j = 22
  /-- All cells together are worth `66` to the agent `2`. -/
  total : ∑ i, ∑ j, V 2 i j = 66
  /-- The agents `1` and `2` accept no row but the first. -/
  row_lt : ∀ k, k ≠ 0 → ∀ i, i ≠ 0 → ∑ j, V k i j < 21
  /-- The agents `0` and `2` accept no column but the first. -/
  col_lt : ∀ k, k ≠ 1 → ∀ j, j ≠ 0 → ∑ i, V k i j < 21
  /-- No allocation of the cells gives every agent `21`. -/
  noAlloc : ∀ A : Fin 3 → Fin 3 → Fin 3, ∃ k, ∑ i, ∑ j, (if A i j = k then V k i j else 0) < 21
  /-- The first cell is valuable. -/
  corner : ∑ i, V 0 i 0 + ∑ j, V 1 0 j + ∑ j, V 2 0 j + ∑ i, V 2 i 0 - 88 ≤
    2 * (V 0 0 0 + V 1 0 0 + V 2 0 0)

/-! ## The case tree -/

/-- The values of the cells, numbered as in `Tree.lean`. -/
def cellVal (V : Fin 3 → Fin 3 → Fin 3 → ℝ) (k : Fin 3) (i : ℕ) : ℝ :=
  V k (Fin.ofNat 3 (i / 3)) (Fin.ofNat 3 i)

/-- The inequalities that the case tree starts from. The bundles `7`, `56` and `448` are the rows,
`73`, `146` and `292` the columns, and `511` holds all cells. -/
def baseFacts : List Fact :=
  [atLeast 0 7 22, atMost 0 7 22, atLeast 0 56 22, atMost 0 56 22, atLeast 0 448 22,
    atMost 0 448 22, atLeast 1 73 22, atMost 1 73 22, atLeast 1 146 22, atMost 1 146 22,
    atLeast 1 292 22, atMost 1 292 22, atLeast 2 511 66, lessThan 1 56 21, lessThan 1 448 21,
    lessThan 2 56 21, lessThan 2 448 21, lessThan 0 146 21, lessThan 0 292 21,
    lessThan 2 146 21, lessThan 2 292 21,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1], 0, false⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0], 0, false⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0], 0, false⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0], 0, false⟩,
    ⟨[1, 0, 0, -1, 0, 0, -1, 0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, -1, 0, 0],
      -88, false⟩]

/-- The rows and the columns, worth `22` to the agents `0` and `1`. -/
def baseAccepted : List (Fin 3 × ℕ) :=
  [(0, 7), (0, 56), (0, 448), (1, 73), (1, 146), (1, 292)]

/-- The case tree, found by a computer search. -/
def tree : Tree :=
  (.split 2 67 (.leaf [(0, 1), (13, 1), (16, 1), (21, 1), (25, 1)]) (.cut 0 56 2 67 1 (.split 1 50
  (.leaf [(0, 1), (1, 1), (11, 1), (13, 1)]) (.cut 0 448 1 50 2 (.split 0 216 (.leaf [(0, 1), (7,
  1), (9, 1), (23, 1)]) (.cut 0 216 1 292 2 (.split 2 11 (.leaf [(0, 1), (19, 1), (23, 1), (27,
  1), (28, 1)]) (.cut 1 292 2 11 0 (.split 0 296 (.leaf [(0, 1), (1, 1), (11, 1), (13, 1)]) (.cut
  0 296 1 146 2 (.split 2 325 (.leaf [(0, 1), (23, 1), (26, 1), (30, 1)]) (.cut 0 56 2 325 1 (.cut
  1 146 2 325 0 (.split 2 452 (.leaf [(0, 1), (8, 1), (26, 1), (29, 1)]) (.cut 0 56 2 452 1
  (.split 2 194 (.leaf [(0, 2), (6, 1), (10, 3), (12, 3), (28, 7), (31, 4), (32, 4), (35, 2), (36,
  3), (39, 1)]) (.cut 0 56 2 194 1 (.cut 1 292 2 194 0 (.split 2 44 (.split 2 19 (.leaf [(0, 1),
  (1, 1), (32, 1), (36, 1)]) (.cut 1 292 2 19 0 (.split 2 138 (.leaf [(0, 3), (6, 1), (12, 4),
  (16, 3), (34, 7), (37, 4), (38, 4), (41, 2), (42, 3), (45, 1)]) (.cut 1 292 2 138 0 (.split 2
  131 (.leaf [(0, 1), (5, 1), (36, 1), (40, 1), (47, 1)]) (.cut 1 292 2 131 0 (.split 0 416 (.leaf
  [(0, 1), (1, 1), (28, 1), (30, 1)]) (.split 2 73 (.leaf [(0, 1), (39, 1), (46, 1), (47, 1)])
  (.cut 0 416 2 73 1 (.split 0 304 (.leaf [(0, 1), (8, 1), (31, 1), (33, 1)]) (.cut 0 304 2 73 1
  (.split 1 49 (.split 1 141 (.leaf [(0, 1), (1, 1), (2, 2), (4, 3), (17, 4), (38, 6), (40, 9),
  (42, 6), (45, 5), (46, 6)]) (.cut 0 304 1 141 2 (.split 1 34 (.leaf [(0, 3), (3, 1), (4, 3), (6,
  2), (17, 4), (40, 5), (42, 8), (44, 9), (47, 5), (48, 5)]) (.cut 0 448 1 34 2 (.leaf [(0, 2),
  (2, 1), (16, 2), (25, 1), (29, 4), (47, 7), (50, 3), (51, 5), (54, 2), (55, 2)]))))) (.cut 0 448
  1 49 2 (.split 2 37 (.leaf [(0, 4), (1, 3), (27, 3), (29, 1), (45, 8), (48, 4), (49, 8), (52,
  2), (56, 2)]) (.cut 1 146 2 37 0 (.split 0 33 (.leaf [(0, 3), (1, 4), (12, 2), (14, 4), (17, 1),
  (35, 6), (37, 9), (39, 10), (52, 6), (53, 6)]) (.cut 0 33 1 146 2 (.leaf [(0, 1), (17, 1), (26,
  2), (30, 4), (32, 1), (48, 7), (51, 4), (52, 4), (55, 3), (56, 2)])))))))))))))))))) (.cut 1 146
  2 44 0 (.cut 0 448 2 44 1 (.split 1 134 (.leaf [(0, 1), (1, 1), (28, 1), (30, 2), (32, 1), (35,
  1), (36, 1)]) (.cut 0 56 1 134 2 (.split 2 34 (.split 2 293 (.leaf [(0, 1), (1, 4), (15, 1),
  (21, 5), (37, 7), (40, 2), (41, 6), (44, 3), (48, 2)]) (.cut 1 146 2 293 0 (.split 2 10 (.leaf
  [(0, 1), (3, 2), (4, 2), (17, 2), (23, 3), (39, 7), (42, 3), (43, 3), (46, 4), (47, 2)]) (.cut 0
  448 2 10 1 (.split 1 10 (.leaf [(0, 1), (1, 1), (35, 1), (37, 1), (39, 1), (43, 1)]) (.cut 1 292
  2 10 0 (.split 2 324 (.leaf [(0, 1), (7, 3), (8, 2), (21, 1), (27, 4), (43, 7), (46, 3), (47,
  3), (50, 4), (51, 1)]) (.cut 1 146 2 324 0 (.cut 0 448 1 10 2 (.split 2 66 (.leaf [(0, 2), (1,
  1), (10, 2), (11, 2), (30, 5), (46, 8), (49, 3), (50, 4), (53, 4), (54, 2)]) (.cut 1 292 2 66 0
  (.leaf [(0, 1), (3, 2), (5, 1), (9, 5), (15, 2), (35, 6), (37, 8), (39, 8), (52, 6), (53,
  6)])))))))))))) (.cut 0 448 2 34 1 (.split 2 259 (.split 2 196 (.leaf [(0, 1), (1, 1), (39, 1),
  (42, 1)]) (.cut 0 56 2 196 1 (.split 2 10 (.leaf [(0, 1), (3, 2), (19, 4), (25, 1), (41, 7),
  (44, 5), (45, 3), (48, 4), (49, 2)]) (.cut 0 448 2 10 1 (.split 1 6 (.leaf [(0, 4), (1, 3), (3,
  2), (6, 1), (19, 3), (37, 6), (39, 9), (41, 8), (44, 5), (45, 6)]) (.cut 0 56 1 6 2 (.cut 0 448
  1 6 2 (.split 2 72 (.leaf [(0, 7), (1, 4), (2, 2), (8, 2), (24, 3), (30, 1), (46, 12), (53, 10),
  (54, 8)]) (.cut 1 6 2 72 0 (.leaf [(0, 5), (2, 5), (3, 5), (4, 6), (5, 3), (7, 2), (10, 1), (23,
  3), (37, 5), (39, 5), (41, 1), (43, 4), (45, 3), (47, 10), (49, 1), (54, 5), (55, 5), (60,
  5)])))))))))) (.cut 0 56 2 259 1 (.split 1 22 (.split 1 416 (.leaf [(0, 1), (1, 1), (37, 1),
  (39, 1)]) (.cut 0 7 1 416 2 (.split 2 7 (.leaf [(0, 1), (43, 1), (46, 1), (47, 1)]) (.cut 1 416
  2 7 0 (.split 1 197 (.split 1 66 (.leaf [(0, 2), (1, 1), (9, 3), (13, 3), (22, 5), (40, 7), (42,
  10), (44, 4), (47, 4), (48, 4)]) (.cut 0 56 1 66 2 (.split 2 66 (.leaf [(0, 1), (1, 1), (48, 1),
  (51, 1)]) (.cut 0 56 2 66 1 (.leaf [(0, 1), (4, 1), (9, 3), (16, 3), (25, 5), (43, 5), (45, 11),
  (47, 5), (50, 5), (51, 4)]))))) (.cut 0 56 1 197 2 (.split 2 97 (.leaf [(0, 3), (1, 2), (5, 2),
  (31, 4), (47, 7), (50, 1), (51, 2), (54, 5), (55, 3)]) (.cut 1 146 2 97 0 (.split 1 262 (.split
  1 49 (.leaf [(0, 4), (1, 5), (11, 2), (13, 1), (26, 4), (44, 5), (46, 9), (48, 8), (51, 4), (52,
  3)]) (.cut 0 448 1 49 2 (.split 2 33 (.leaf [(0, 3), (1, 4), (17, 3), (30, 2), (36, 1), (52, 9),
  (55, 4), (56, 4), (59, 5), (60, 2)]) (.cut 0 448 2 33 1 (.leaf [(0, 1), (14, 2), (16, 1), (20,
  5), (29, 5), (47, 6), (49, 11), (51, 4), (54, 4), (55, 4)]))))) (.cut 0 56 1 262 2 (.split 2 10
  (.leaf [(0, 3), (1, 3), (9, 1), (16, 2), (29, 1), (35, 1), (51, 7), (54, 2), (58, 4), (59, 5)])
  (.cut 1 292 2 10 0 (.split 0 66 (.leaf [(0, 2), (1, 4), (5, 3), (21, 2), (28, 5), (41, 6), (43,
  8), (45, 8), (58, 4), (59, 3)]) (.cut 0 66 1 292 2 (.split 2 76 (.leaf [(0, 3), (1, 1), (5, 1),
  (20, 1), (37, 4), (55, 7), (58, 3), (59, 2), (62, 3), (63, 4)]) (.cut 1 146 2 76 0 (.split 2 66
  (.leaf [(0, 1), (3, 1), (57, 1), (65, 1)]) (.cut 1 292 2 66 0 (.leaf [(0, 1), (2, 2), (6, 1),
  (14, 5), (33, 5), (46, 4), (48, 11), (50, 6), (63, 4), (64, 4)]))))))))))))))))))) (.cut 0 448 1
  22 2 (.split 2 324 (.leaf [(0, 1), (1, 1), (42, 1), (49, 1)]) (.cut 0 56 2 324 1 (.split 1 6
  (.leaf [(0, 4), (1, 3), (5, 1), (7, 1), (11, 3), (38, 7), (40, 10), (42, 6), (45, 6), (46, 6)])
  (.cut 0 56 1 6 2 (.cut 0 448 1 6 2 (.split 0 433 (.leaf [(0, 6), (1, 6), (2, 6), (3, 8), (4, 3),
  (8, 1), (10, 1), (14, 3), (37, 6), (39, 6), (41, 1), (43, 4), (47, 12), (54, 6), (55, 6), (60,
  6)]) (.cut 0 433 1 6 2 (.leaf [(0, 5), (2, 2), (3, 2), (26, 1), (30, 2), (32, 1), (48, 8), (55,
  6), (56, 6)])))))))))))))))))))))))))))))))))))))

theorem tree_check : tree.check 21 baseFacts baseAccepted = true := by
  decide +kernel

/-! ## The case tree applies -/

variable {V : Fin 3 → Fin 3 → Fin 3 → ℝ}

theorem bundleVal_cellVal (V : Fin 3 → Fin 3 → Fin 3 → ℝ) (k : Fin 3) (m : ℕ) :
    bundleVal (cellVal V) k m =
      ∑ i : Fin 3, ∑ j : Fin 3, if m.testBit (3 * i + j) then V k i j else 0 := by
  simp [bundleVal, cellVal, Finset.sum_range_succ, Fin.sum_univ_three, Fin.ofNat, ← add_assoc]

/-- Two agents who accept disjoint bundles leave a bundle to the third that they do not accept. -/
theorem Obstruction.cut (h : Obstruction V) (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (m n : ℕ) (hmn : m &&& n = 0) (hm : 21 ≤ bundleVal (cellVal V) a m)
    (hn : 21 ≤ bundleVal (cellVal V) b n) :
    bundleVal (cellVal V) c (511 ^^^ (m ||| n)) < 21 := by
  have hdisj (t : ℕ) : m.testBit t = true → n.testBit t = false := fun h1 => by
    have := congrArg (fun z => z.testBit t) hmn
    simpa [h1] using this
  rw [bundleVal_cellVal] at hm hn ⊢
  obtain ⟨k, hk⟩ := h.noAlloc fun i j =>
    if m.testBit (3 * i + j) then a else if n.testBit (3 * i + j) then b else c
  have hk3 : k = a ∨ k = b ∨ k = c := by
    clear hk hm hn
    revert a b c k
    decide
  rcases hk3 with rfl | rfl | rfl
  · refine absurd hk (not_lt.2 (hm.trans_eq ?_))
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    cases h1 : m.testBit (3 * i + j) <;> cases h2 : n.testBit (3 * i + j) <;>
      simp [hab.symm, hac.symm]
  · refine absurd hk (not_lt.2 (hn.trans_eq ?_))
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := hdisj (3 * i + j)
    have := hbc.symm
    cases h1 : m.testBit (3 * i + j) <;> cases h2 : n.testBit (3 * i + j) <;>
      simp_all
  · refine lt_of_eq_of_lt ?_ hk
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h9 : (511 : ℕ).testBit (3 * i + j) = true := by
      revert i j
      decide
    rw [Nat.testBit_xor, Nat.testBit_or, h9]
    cases h1 : m.testBit (3 * i + j) <;> cases h2 : n.testBit (3 * i + j) <;>
      simp [hac, hbc]

theorem Obstruction.baseFacts_hold (h : Obstruction V) (h1 : V 2 1 1 ≤ V 2 2 2)
    (h2 : V 2 1 1 ≤ V 2 1 2) (h3 : V 2 1 1 ≤ V 2 2 1) (h4 : V 2 2 1 ≤ V 2 1 2) :
    ∀ f ∈ baseFacts, f.Holds (values (cellVal V)) := by
  have hr0 := h.row 0
  have hr1 := h.row 1
  have hr2 := h.row 2
  have hc0 := h.col 0
  have hc1 := h.col 1
  have hc2 := h.col 2
  have ht := h.total
  have hl1 := h.row_lt 1 (by decide) 1 (by decide)
  have hl2 := h.row_lt 1 (by decide) 2 (by decide)
  have hl3 := h.row_lt 2 (by decide) 1 (by decide)
  have hl4 := h.row_lt 2 (by decide) 2 (by decide)
  have hm1 := h.col_lt 0 (by decide) 1 (by decide)
  have hm2 := h.col_lt 0 (by decide) 2 (by decide)
  have hm3 := h.col_lt 2 (by decide) 1 (by decide)
  have hm4 := h.col_lt 2 (by decide) 2 (by decide)
  have hco := h.corner
  simp only [Fin.sum_univ_three] at hr0 hr1 hr2 hc0 hc1 hc2 ht hl1 hl2 hl3 hl4 hm1 hm2 hm3 hm4 hco
  simp only [baseFacts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨atLeast_holds ?_, atMost_holds ?_, atLeast_holds ?_, atMost_holds ?_, atLeast_holds ?_,
    atMost_holds ?_, atLeast_holds ?_, atMost_holds ?_, atLeast_holds ?_, atMost_holds ?_,
    atLeast_holds ?_, atMost_holds ?_, atLeast_holds ?_, lessThan_holds ?_, lessThan_holds ?_,
    lessThan_holds ?_, lessThan_holds ?_, lessThan_holds ?_, lessThan_holds ?_,
    lessThan_holds ?_, lessThan_holds ?_, ⟨?_, by simp⟩, ⟨?_, by simp⟩, ⟨?_, by simp⟩,
    ⟨?_, by simp⟩, ⟨?_, by simp⟩⟩
  all_goals first
    | (rw [bundleVal_cellVal]
       simp [Fin.sum_univ_three, Nat.testBit]
       linarith)
    | (simp [dot, values, cellVal, Fin.ofNat]
       linarith)

/-- There is no obstruction whose cells off the first row and column are in this order. -/
theorem Obstruction.false_of_le (h : Obstruction V) (h1 : V 2 1 1 ≤ V 2 2 2)
    (h2 : V 2 1 1 ≤ V 2 1 2) (h3 : V 2 1 1 ≤ V 2 2 1) (h4 : V 2 2 1 ≤ V 2 1 2) : False := by
  have hx : ∀ y ∈ values (cellVal V), 0 ≤ y := by
    simp only [values, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.nonneg _ _ _
  have hacc : ∀ p ∈ baseAccepted, ((21 : ℤ) : ℝ) ≤ bundleVal (cellVal V) p.1 p.2 := by
    have hr0 := h.row 0
    have hr1 := h.row 1
    have hr2 := h.row 2
    have hc0 := h.col 0
    have hc1 := h.col 1
    have hc2 := h.col 2
    simp only [Fin.sum_univ_three] at hr0 hr1 hr2 hc0 hc1 hc2
    simp only [baseAccepted, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true, bundleVal_cellVal]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp [Fin.sum_univ_three, Nat.testBit]
      linarith
  have := tree.check_sound (rho := 21) hx (fun a b c hab hac hbc m n hmn hm hn => by
    have := h.cut a b c hab hac hbc m n hmn (by exact_mod_cast hm) (by exact_mod_cast hn)
    exact_mod_cast this) baseFacts baseAccepted (h.baseFacts_hold h1 h2 h3 h4) hacc
  rw [tree_check] at this
  exact Bool.noConfusion this

/-! ## Symmetry -/

/-- The obstruction with the rows `1` and `2` exchanged. -/
theorem Obstruction.swapRows (h : Obstruction V) :
    Obstruction fun k i j => V k (Equiv.swap 1 2 i) j where
  nonneg k i j := h.nonneg _ _ _
  row i := h.row _
  col j := (Equiv.sum_comp (Equiv.swap 1 2) fun i => V 1 i j).trans (h.col j)
  total := (Equiv.sum_comp (Equiv.swap 1 2) fun i => ∑ j, V 2 i j).trans h.total
  row_lt k hk i hi := h.row_lt k hk _ (by revert i; decide)
  col_lt k hk j hj :=
    (Equiv.sum_comp (Equiv.swap 1 2) fun i => V k i j).trans_lt (h.col_lt k hk j hj)
  noAlloc A := by
    obtain ⟨k, hk⟩ := h.noAlloc fun i j => A (Equiv.swap 1 2 i) j
    refine ⟨k, lt_of_eq_of_lt ?_ hk⟩
    rw [← Equiv.sum_comp (Equiv.swap (1 : Fin 3) 2)]
    simp
  corner := by
    have := h.corner
    simp only [Fin.sum_univ_three] at this ⊢
    have e0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have e1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    have e2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    rw [e0, e1, e2]
    linarith

/-- The obstruction with the rows and the columns, and the agents `0` and `1`, exchanged. -/
theorem Obstruction.transpose (h : Obstruction V) :
    Obstruction fun k i j => V (Equiv.swap 0 1 k) j i where
  nonneg k i j := h.nonneg _ _ _
  row i := by simpa using h.col i
  col j := by simpa using h.row j
  total := by
    rw [Finset.sum_comm]
    have e2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    simpa [e2] using h.total
  row_lt k hk i hi := h.col_lt _ (by revert k; decide) i hi
  col_lt k hk j hj := h.row_lt _ (by revert k; decide) j hj
  noAlloc A := by
    obtain ⟨k, hk⟩ := h.noAlloc fun i j => Equiv.swap 0 1 (A j i)
    refine ⟨Equiv.swap 0 1 k, lt_of_eq_of_lt ?_ hk⟩
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Equiv.swap_apply_eq_iff]
  corner := by
    have := h.corner
    have e2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    simp only [Fin.sum_univ_three, Equiv.swap_apply_left, Equiv.swap_apply_right, e2] at this ⊢
    linarith

/-- The obstruction with the columns `1` and `2` exchanged. -/
theorem Obstruction.swapCols (h : Obstruction V) :
    Obstruction fun k i j => V k i (Equiv.swap 1 2 j) := by
  simpa using h.transpose.swapRows.transpose

/-- There is no obstruction whose cell `(1, 1)` is the least valuable to the agent `2`. -/
theorem Obstruction.false_of_min (h : Obstruction V) (h1 : V 2 1 1 ≤ V 2 2 2)
    (h2 : V 2 1 1 ≤ V 2 1 2) (h3 : V 2 1 1 ≤ V 2 2 1) : False := by
  have e2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  rcases le_total (V 2 2 1) (V 2 1 2) with h4 | h4
  · exact h.false_of_le h1 h2 h3 h4
  · exact h.transpose.false_of_le (by simpa [e2] using h1) (by simpa [e2] using h3)
      (by simpa [e2] using h2) (by simpa [e2] using h4)

/-- There is no obstruction. -/
theorem not_obstruction : ¬ Obstruction V := by
  intro h
  have e1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have e2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  rcases le_total (V 2 1 1) (V 2 1 2) with a | a <;> rcases le_total (V 2 2 1) (V 2 2 2) with b | b
  · rcases le_total (V 2 1 1) (V 2 2 1) with c | c
    · exact h.false_of_min (c.trans b) a c
    · refine h.swapRows.false_of_min ?_ ?_ ?_ <;> simp only [e1, e2] <;> linarith
  · rcases le_total (V 2 1 1) (V 2 2 2) with c | c
    · exact h.false_of_min c a (c.trans b)
    · refine h.swapRows.swapCols.false_of_min ?_ ?_ ?_ <;> simp only [e1, e2] <;> linarith
  · rcases le_total (V 2 1 2) (V 2 2 1) with c | c
    · refine h.swapCols.false_of_min ?_ ?_ ?_ <;> simp only [e1, e2] <;> linarith
    · refine h.swapRows.false_of_min ?_ ?_ ?_ <;> simp only [e1, e2] <;> linarith
  · rcases le_total (V 2 1 2) (V 2 2 2) with c | c
    · refine h.swapCols.false_of_min ?_ ?_ ?_ <;> simp only [e1, e2] <;> linarith
    · refine h.swapRows.swapCols.false_of_min ?_ ?_ ?_ <;> simp only [e1, e2] <;> linarith

end LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over22
