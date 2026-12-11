module

public import LoopGT.Domains.MaximinShare.Claims.MmsThreeAgentsGoodsUpper1Over25.Cases1
public import LoopGT.Domains.MaximinShare.Claims.MmsThreeAgentsGoodsUpper1Over25.Cases2
public import LoopGT.Domains.MaximinShare.Claims.MmsThreeAgentsGoodsUpper1Over25.Cases3

/-!
# All combinations of patterns

The case trees refute every combination of patterns of the three pairs of agents
(`not_first`).
-/

@[expose] public section

namespace LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over25

variable {ι : Type} [Fintype ι] {w : Fin 3 → ι → ℝ} {P : Fin 3 → ι → Fin 3}

/-- The pattern `l` does not occur. -/
def NoView (w : Fin 3 → ι → ℝ) (P : Fin 3 → ι → Fin 3) (l : List Lit) : Prop :=
  ∀ (r c : Fin 3) (x y : Bool), r ≠ c → ¬ View w P l r c x y

theorem row_1_10200 (h : First w P)
    (h1 : View w P pat1 0 1 false false) (h2 : View w P pat1 0 2 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_1_10200_g h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_10200_11200 h h1 h2 h3
    · exact case_1_10200_11201 h h1 h2 h3
    · exact case_1_10200_11210 h h1 h2 h3
    · exact case_1_10200_11211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_10200_12100 h h1 h2 h3
    · exact case_1_10200_12101 h h1 h2 h3
    · exact case_1_10200_12110 h h1 h2 h3
    · exact case_1_10200_12111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_10200_21200 h h1 h2 h3
    · exact case_1_10200_21201 h h1 h2 h3
    · exact case_1_10200_21210 h h1 h2 h3
    · exact case_1_10200_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_10200_22100 h h1 h2 h3
    · exact case_1_10200_22101 h h1 h2 h3
    · exact case_1_10200_22110 h h1 h2 h3
    · exact case_1_10200_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_10200_31200 h h1 h2 h3
    · exact case_1_10200_31201 h h1 h2 h3
    · exact case_1_10200_31210 h h1 h2 h3
    · exact case_1_10200_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_10200_32100 h h1 h2 h3
    · exact case_1_10200_32101 h h1 h2 h3
    · exact case_1_10200_32110 h h1 h2 h3
    · exact case_1_10200_32111 h h1 h2 h3

theorem row_1_10210 (h : First w P)
    (h1 : View w P pat1 0 1 false false) (h2 : View w P pat1 0 2 true false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_1_10210_g h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_10210_11200 h h1 h2 h3
    · exact case_1_10210_11201 h h1 h2 h3
    · exact case_1_10210_11210 h h1 h2 h3
    · exact case_1_10210_11211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_10210_12100 h h1 h2 h3
    · exact case_1_10210_12101 h h1 h2 h3
    · exact case_1_10210_12110 h h1 h2 h3
    · exact case_1_10210_12111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_10210_21200 h h1 h2 h3
    · exact case_1_10210_21201 h h1 h2 h3
    · exact case_1_10210_21210 h h1 h2 h3
    · exact case_1_10210_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_10210_22100 h h1 h2 h3
    · exact case_1_10210_22101 h h1 h2 h3
    · exact case_1_10210_22110 h h1 h2 h3
    · exact case_1_10210_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_10210_31200 h h1 h2 h3
    · exact case_1_10210_31201 h h1 h2 h3
    · exact case_1_10210_31210 h h1 h2 h3
    · exact case_1_10210_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_10210_32100 h h1 h2 h3
    · exact case_1_10210_32101 h h1 h2 h3
    · exact case_1_10210_32110 h h1 h2 h3
    · exact case_1_10210_32111 h h1 h2 h3

theorem row_1_12000 (h : First w P)
    (h1 : View w P pat1 0 1 false false) (h2 : View w P pat1 2 0 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_1_12000_g h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_12000_11200 h h1 h2 h3
    · exact case_1_12000_11201 h h1 h2 h3
    · exact case_1_12000_11210 h h1 h2 h3
    · exact case_1_12000_11211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_12000_12100 h h1 h2 h3
    · exact case_1_12000_12101 h h1 h2 h3
    · exact case_1_12000_12110 h h1 h2 h3
    · exact case_1_12000_12111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_12000_21200 h h1 h2 h3
    · exact case_1_12000_21201 h h1 h2 h3
    · exact case_1_12000_21210 h h1 h2 h3
    · exact case_1_12000_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_12000_22100 h h1 h2 h3
    · exact case_1_12000_22101 h h1 h2 h3
    · exact case_1_12000_22110 h h1 h2 h3
    · exact case_1_12000_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_12000_31200 h h1 h2 h3
    · exact case_1_12000_31201 h h1 h2 h3
    · exact case_1_12000_31210 h h1 h2 h3
    · exact case_1_12000_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_12000_32100 h h1 h2 h3
    · exact case_1_12000_32101 h h1 h2 h3
    · exact case_1_12000_32110 h h1 h2 h3
    · exact case_1_12000_32111 h h1 h2 h3

theorem row_1_12001 (h : First w P)
    (h1 : View w P pat1 0 1 false false) (h2 : View w P pat1 2 0 false true) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_1_12001_g h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_12001_11200 h h1 h2 h3
    · exact case_1_12001_11201 h h1 h2 h3
    · exact case_1_12001_11210 h h1 h2 h3
    · exact case_1_12001_11211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_12001_12100 h h1 h2 h3
    · exact case_1_12001_12101 h h1 h2 h3
    · exact case_1_12001_12110 h h1 h2 h3
    · exact case_1_12001_12111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_12001_21200 h h1 h2 h3
    · exact case_1_12001_21201 h h1 h2 h3
    · exact case_1_12001_21210 h h1 h2 h3
    · exact case_1_12001_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_12001_22100 h h1 h2 h3
    · exact case_1_12001_22101 h h1 h2 h3
    · exact case_1_12001_22110 h h1 h2 h3
    · exact case_1_12001_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_12001_31200 h h1 h2 h3
    · exact case_1_12001_31201 h h1 h2 h3
    · exact case_1_12001_31210 h h1 h2 h3
    · exact case_1_12001_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_12001_32100 h h1 h2 h3
    · exact case_1_12001_32101 h h1 h2 h3
    · exact case_1_12001_32110 h h1 h2 h3
    · exact case_1_12001_32111 h h1 h2 h3

theorem row_1_20200 (h : First w P)
    (h1 : View w P pat1 0 1 false false) (h2 : View w P pat2 0 2 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_1_20200_g h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_20200_11200 h h1 h2 h3
    · exact case_1_20200_11201 h h1 h2 h3
    · exact case_1_20200_11210 h h1 h2 h3
    · exact case_1_20200_11211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_20200_12100 h h1 h2 h3
    · exact case_1_20200_12101 h h1 h2 h3
    · exact case_1_20200_12110 h h1 h2 h3
    · exact case_1_20200_12111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_20200_21200 h h1 h2 h3
    · exact case_1_20200_21201 h h1 h2 h3
    · exact case_1_20200_21210 h h1 h2 h3
    · exact case_1_20200_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_20200_22100 h h1 h2 h3
    · exact case_1_20200_22101 h h1 h2 h3
    · exact case_1_20200_22110 h h1 h2 h3
    · exact case_1_20200_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_20200_31200 h h1 h2 h3
    · exact case_1_20200_31201 h h1 h2 h3
    · exact case_1_20200_31210 h h1 h2 h3
    · exact case_1_20200_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_20200_32100 h h1 h2 h3
    · exact case_1_20200_32101 h h1 h2 h3
    · exact case_1_20200_32110 h h1 h2 h3
    · exact case_1_20200_32111 h h1 h2 h3

theorem row_1_20210 (h : First w P)
    (h1 : View w P pat1 0 1 false false) (h2 : View w P pat2 0 2 true false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_1_20210_g h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_20210_11200 h h1 h2 h3
    · exact case_1_20210_11201 h h1 h2 h3
    · exact case_1_20210_11210 h h1 h2 h3
    · exact case_1_20210_11211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_20210_12100 h h1 h2 h3
    · exact case_1_20210_12101 h h1 h2 h3
    · exact case_1_20210_12110 h h1 h2 h3
    · exact case_1_20210_12111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_20210_21200 h h1 h2 h3
    · exact case_1_20210_21201 h h1 h2 h3
    · exact case_1_20210_21210 h h1 h2 h3
    · exact case_1_20210_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_20210_22100 h h1 h2 h3
    · exact case_1_20210_22101 h h1 h2 h3
    · exact case_1_20210_22110 h h1 h2 h3
    · exact case_1_20210_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_20210_31200 h h1 h2 h3
    · exact case_1_20210_31201 h h1 h2 h3
    · exact case_1_20210_31210 h h1 h2 h3
    · exact case_1_20210_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_20210_32100 h h1 h2 h3
    · exact case_1_20210_32101 h h1 h2 h3
    · exact case_1_20210_32110 h h1 h2 h3
    · exact case_1_20210_32111 h h1 h2 h3

theorem row_1_22000 (h : First w P)
    (h1 : View w P pat1 0 1 false false) (h2 : View w P pat2 2 0 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_1_22000_g h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_22000_11200 h h1 h2 h3
    · exact case_1_22000_11201 h h1 h2 h3
    · exact case_1_22000_11210 h h1 h2 h3
    · exact case_1_22000_11211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_22000_12100 h h1 h2 h3
    · exact case_1_22000_12101 h h1 h2 h3
    · exact case_1_22000_12110 h h1 h2 h3
    · exact case_1_22000_12111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_22000_21200 h h1 h2 h3
    · exact case_1_22000_21201 h h1 h2 h3
    · exact case_1_22000_21210 h h1 h2 h3
    · exact case_1_22000_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_22000_22100 h h1 h2 h3
    · exact case_1_22000_22101 h h1 h2 h3
    · exact case_1_22000_22110 h h1 h2 h3
    · exact case_1_22000_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_22000_31200 h h1 h2 h3
    · exact case_1_22000_31201 h h1 h2 h3
    · exact case_1_22000_31210 h h1 h2 h3
    · exact case_1_22000_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_22000_32100 h h1 h2 h3
    · exact case_1_22000_32101 h h1 h2 h3
    · exact case_1_22000_32110 h h1 h2 h3
    · exact case_1_22000_32111 h h1 h2 h3

theorem row_1_22001 (h : First w P)
    (h1 : View w P pat1 0 1 false false) (h2 : View w P pat2 2 0 false true) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_1_22001_g h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_22001_11200 h h1 h2 h3
    · exact case_1_22001_11201 h h1 h2 h3
    · exact case_1_22001_11210 h h1 h2 h3
    · exact case_1_22001_11211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_22001_12100 h h1 h2 h3
    · exact case_1_22001_12101 h h1 h2 h3
    · exact case_1_22001_12110 h h1 h2 h3
    · exact case_1_22001_12111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_22001_21200 h h1 h2 h3
    · exact case_1_22001_21201 h h1 h2 h3
    · exact case_1_22001_21210 h h1 h2 h3
    · exact case_1_22001_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_22001_22100 h h1 h2 h3
    · exact case_1_22001_22101 h h1 h2 h3
    · exact case_1_22001_22110 h h1 h2 h3
    · exact case_1_22001_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_22001_31200 h h1 h2 h3
    · exact case_1_22001_31201 h h1 h2 h3
    · exact case_1_22001_31210 h h1 h2 h3
    · exact case_1_22001_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_22001_32100 h h1 h2 h3
    · exact case_1_22001_32101 h h1 h2 h3
    · exact case_1_22001_32110 h h1 h2 h3
    · exact case_1_22001_32111 h h1 h2 h3

theorem row_1_30200 (h : First w P)
    (h1 : View w P pat1 0 1 false false) (h2 : View w P pat3 0 2 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_1_30200_g h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_30200_11200 h h1 h2 h3
    · exact case_1_30200_11201 h h1 h2 h3
    · exact case_1_30200_11210 h h1 h2 h3
    · exact case_1_30200_11211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_30200_12100 h h1 h2 h3
    · exact case_1_30200_12101 h h1 h2 h3
    · exact case_1_30200_12110 h h1 h2 h3
    · exact case_1_30200_12111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_30200_21200 h h1 h2 h3
    · exact case_1_30200_21201 h h1 h2 h3
    · exact case_1_30200_21210 h h1 h2 h3
    · exact case_1_30200_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_30200_22100 h h1 h2 h3
    · exact case_1_30200_22101 h h1 h2 h3
    · exact case_1_30200_22110 h h1 h2 h3
    · exact case_1_30200_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_30200_31200 h h1 h2 h3
    · exact case_1_30200_31201 h h1 h2 h3
    · exact case_1_30200_31210 h h1 h2 h3
    · exact case_1_30200_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_30200_32100 h h1 h2 h3
    · exact case_1_30200_32101 h h1 h2 h3
    · exact case_1_30200_32110 h h1 h2 h3
    · exact case_1_30200_32111 h h1 h2 h3

theorem row_1_30210 (h : First w P)
    (h1 : View w P pat1 0 1 false false) (h2 : View w P pat3 0 2 true false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_1_30210_g h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_30210_11200 h h1 h2 h3
    · exact case_1_30210_11201 h h1 h2 h3
    · exact case_1_30210_11210 h h1 h2 h3
    · exact case_1_30210_11211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_30210_12100 h h1 h2 h3
    · exact case_1_30210_12101 h h1 h2 h3
    · exact case_1_30210_12110 h h1 h2 h3
    · exact case_1_30210_12111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_30210_21200 h h1 h2 h3
    · exact case_1_30210_21201 h h1 h2 h3
    · exact case_1_30210_21210 h h1 h2 h3
    · exact case_1_30210_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_30210_22100 h h1 h2 h3
    · exact case_1_30210_22101 h h1 h2 h3
    · exact case_1_30210_22110 h h1 h2 h3
    · exact case_1_30210_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_30210_31200 h h1 h2 h3
    · exact case_1_30210_31201 h h1 h2 h3
    · exact case_1_30210_31210 h h1 h2 h3
    · exact case_1_30210_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_30210_32100 h h1 h2 h3
    · exact case_1_30210_32101 h h1 h2 h3
    · exact case_1_30210_32110 h h1 h2 h3
    · exact case_1_30210_32111 h h1 h2 h3

theorem row_1_32000 (h : First w P)
    (h1 : View w P pat1 0 1 false false) (h2 : View w P pat3 2 0 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_1_32000_g h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_32000_11200 h h1 h2 h3
    · exact case_1_32000_11201 h h1 h2 h3
    · exact case_1_32000_11210 h h1 h2 h3
    · exact case_1_32000_11211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_32000_12100 h h1 h2 h3
    · exact case_1_32000_12101 h h1 h2 h3
    · exact case_1_32000_12110 h h1 h2 h3
    · exact case_1_32000_12111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_32000_21200 h h1 h2 h3
    · exact case_1_32000_21201 h h1 h2 h3
    · exact case_1_32000_21210 h h1 h2 h3
    · exact case_1_32000_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_32000_22100 h h1 h2 h3
    · exact case_1_32000_22101 h h1 h2 h3
    · exact case_1_32000_22110 h h1 h2 h3
    · exact case_1_32000_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_32000_31200 h h1 h2 h3
    · exact case_1_32000_31201 h h1 h2 h3
    · exact case_1_32000_31210 h h1 h2 h3
    · exact case_1_32000_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_32000_32100 h h1 h2 h3
    · exact case_1_32000_32101 h h1 h2 h3
    · exact case_1_32000_32110 h h1 h2 h3
    · exact case_1_32000_32111 h h1 h2 h3

theorem row_1_32001 (h : First w P)
    (h1 : View w P pat1 0 1 false false) (h2 : View w P pat3 2 0 false true) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_1_32001_g h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_32001_11200 h h1 h2 h3
    · exact case_1_32001_11201 h h1 h2 h3
    · exact case_1_32001_11210 h h1 h2 h3
    · exact case_1_32001_11211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_32001_12100 h h1 h2 h3
    · exact case_1_32001_12101 h h1 h2 h3
    · exact case_1_32001_12110 h h1 h2 h3
    · exact case_1_32001_12111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_32001_21200 h h1 h2 h3
    · exact case_1_32001_21201 h h1 h2 h3
    · exact case_1_32001_21210 h h1 h2 h3
    · exact case_1_32001_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_32001_22100 h h1 h2 h3
    · exact case_1_32001_22101 h h1 h2 h3
    · exact case_1_32001_22110 h h1 h2 h3
    · exact case_1_32001_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_32001_31200 h h1 h2 h3
    · exact case_1_32001_31201 h h1 h2 h3
    · exact case_1_32001_31210 h h1 h2 h3
    · exact case_1_32001_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_1_32001_32100 h h1 h2 h3
    · exact case_1_32001_32101 h h1 h2 h3
    · exact case_1_32001_32110 h h1 h2 h3
    · exact case_1_32001_32111 h h1 h2 h3

theorem row_1_g (h : First w P)
    (h1 : View w P pat1 0 1 false false) (h2 : View w P pat0 0 2 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_1_g_g h h1 h2 h3
  · obtain ⟨P', h', hv⟩ := h.exchange y
    have h1' := (hv pat1 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat0 0 2 false false (by decide)).2 (view_pat0 h2 _ _)
    have h3' := (hv pat1 1 2 x false (by decide)).2 (by simpa using h3)
    cases x
    · exact case_1_g_11200 h' h1' h2' h3'
    · exact case_1_g_11210 h' h1' h2' h3'
  · obtain ⟨P', h', hv⟩ := h.exchange x
    have h1' := (hv pat1 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat0 0 2 false false (by decide)).2 (view_pat0 h2 _ _)
    have h3' := (hv pat1 2 1 false y (by decide)).2 (by simpa using h3)
    cases y
    · exact case_1_g_12100 h' h1' h2' h3'
    · exact case_1_g_12101 h' h1' h2' h3'
  · obtain ⟨P', h', hv⟩ := h.exchange y
    have h1' := (hv pat1 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat0 0 2 false false (by decide)).2 (view_pat0 h2 _ _)
    have h3' := (hv pat2 1 2 x false (by decide)).2 (by simpa using h3)
    cases x
    · exact case_1_g_21200 h' h1' h2' h3'
    · exact case_1_g_21210 h' h1' h2' h3'
  · obtain ⟨P', h', hv⟩ := h.exchange x
    have h1' := (hv pat1 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat0 0 2 false false (by decide)).2 (view_pat0 h2 _ _)
    have h3' := (hv pat2 2 1 false y (by decide)).2 (by simpa using h3)
    cases y
    · exact case_1_g_22100 h' h1' h2' h3'
    · exact case_1_g_22101 h' h1' h2' h3'
  · obtain ⟨P', h', hv⟩ := h.exchange y
    have h1' := (hv pat1 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat0 0 2 false false (by decide)).2 (view_pat0 h2 _ _)
    have h3' := (hv pat3 1 2 x false (by decide)).2 (by simpa using h3)
    cases x
    · exact case_1_g_31200 h' h1' h2' h3'
    · exact case_1_g_31210 h' h1' h2' h3'
  · obtain ⟨P', h', hv⟩ := h.exchange x
    have h1' := (hv pat1 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat0 0 2 false false (by decide)).2 (view_pat0 h2 _ _)
    have h3' := (hv pat3 2 1 false y (by decide)).2 (by simpa using h3)
    cases y
    · exact case_1_g_32100 h' h1' h2' h3'
    · exact case_1_g_32101 h' h1' h2' h3'

theorem core1 (h : First w P)
    (h1 : View w P pat1 0 1 false false) : False := by
  rcases h.pairState (r := 0) (c := 2) (by decide) with
      h2 | ⟨x, y, h2⟩ | ⟨x, y, h2⟩ | ⟨x, y, h2⟩ | ⟨x, y, h2⟩ | ⟨x, y, h2⟩ | ⟨x, y, h2⟩
  · exact row_1_g h h1 h2
  · obtain ⟨P', h', hv⟩ := h.exchange y
    have h1' := (hv pat1 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat1 0 2 x false (by decide)).2 (by simpa using h2)
    cases x
    · exact row_1_10200 h' h1' h2'
    · exact row_1_10210 h' h1' h2'
  · obtain ⟨P', h', hv⟩ := h.exchange x
    have h1' := (hv pat1 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat1 2 0 false y (by decide)).2 (by simpa using h2)
    cases y
    · exact row_1_12000 h' h1' h2'
    · exact row_1_12001 h' h1' h2'
  · obtain ⟨P', h', hv⟩ := h.exchange y
    have h1' := (hv pat1 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat2 0 2 x false (by decide)).2 (by simpa using h2)
    cases x
    · exact row_1_20200 h' h1' h2'
    · exact row_1_20210 h' h1' h2'
  · obtain ⟨P', h', hv⟩ := h.exchange x
    have h1' := (hv pat1 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat2 2 0 false y (by decide)).2 (by simpa using h2)
    cases y
    · exact row_1_22000 h' h1' h2'
    · exact row_1_22001 h' h1' h2'
  · obtain ⟨P', h', hv⟩ := h.exchange y
    have h1' := (hv pat1 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat3 0 2 x false (by decide)).2 (by simpa using h2)
    cases x
    · exact row_1_30200 h' h1' h2'
    · exact row_1_30210 h' h1' h2'
  · obtain ⟨P', h', hv⟩ := h.exchange x
    have h1' := (hv pat1 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat3 2 0 false y (by decide)).2 (by simpa using h2)
    cases y
    · exact row_1_32000 h' h1' h2'
    · exact row_1_32001 h' h1' h2'

theorem row_2_20200 (h : First w P)
    (n1 : NoView w P pat1)
    (h1 : View w P pat2 0 1 false false) (h2 : View w P pat2 0 2 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_2_20200_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · cases x <;> cases y
    · exact case_2_20200_21200 h h1 h2 h3
    · exact case_2_20200_21201 h h1 h2 h3
    · exact case_2_20200_21210 h h1 h2 h3
    · exact case_2_20200_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_20200_22100 h h1 h2 h3
    · exact case_2_20200_22101 h h1 h2 h3
    · exact case_2_20200_22110 h h1 h2 h3
    · exact case_2_20200_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_20200_31200 h h1 h2 h3
    · exact case_2_20200_31201 h h1 h2 h3
    · exact case_2_20200_31210 h h1 h2 h3
    · exact case_2_20200_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_20200_32100 h h1 h2 h3
    · exact case_2_20200_32101 h h1 h2 h3
    · exact case_2_20200_32110 h h1 h2 h3
    · exact case_2_20200_32111 h h1 h2 h3

theorem row_2_20210 (h : First w P)
    (n1 : NoView w P pat1)
    (h1 : View w P pat2 0 1 false false) (h2 : View w P pat2 0 2 true false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_2_20210_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · cases x <;> cases y
    · exact case_2_20210_21200 h h1 h2 h3
    · exact case_2_20210_21201 h h1 h2 h3
    · exact case_2_20210_21210 h h1 h2 h3
    · exact case_2_20210_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_20210_22100 h h1 h2 h3
    · exact case_2_20210_22101 h h1 h2 h3
    · exact case_2_20210_22110 h h1 h2 h3
    · exact case_2_20210_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_20210_31200 h h1 h2 h3
    · exact case_2_20210_31201 h h1 h2 h3
    · exact case_2_20210_31210 h h1 h2 h3
    · exact case_2_20210_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_20210_32100 h h1 h2 h3
    · exact case_2_20210_32101 h h1 h2 h3
    · exact case_2_20210_32110 h h1 h2 h3
    · exact case_2_20210_32111 h h1 h2 h3

theorem row_2_22000 (h : First w P)
    (n1 : NoView w P pat1)
    (h1 : View w P pat2 0 1 false false) (h2 : View w P pat2 2 0 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_2_22000_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · cases x <;> cases y
    · exact case_2_22000_21200 h h1 h2 h3
    · exact case_2_22000_21201 h h1 h2 h3
    · exact case_2_22000_21210 h h1 h2 h3
    · exact case_2_22000_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_22000_22100 h h1 h2 h3
    · exact case_2_22000_22101 h h1 h2 h3
    · exact case_2_22000_22110 h h1 h2 h3
    · exact case_2_22000_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_22000_31200 h h1 h2 h3
    · exact case_2_22000_31201 h h1 h2 h3
    · exact case_2_22000_31210 h h1 h2 h3
    · exact case_2_22000_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_22000_32100 h h1 h2 h3
    · exact case_2_22000_32101 h h1 h2 h3
    · exact case_2_22000_32110 h h1 h2 h3
    · exact case_2_22000_32111 h h1 h2 h3

theorem row_2_22001 (h : First w P)
    (n1 : NoView w P pat1)
    (h1 : View w P pat2 0 1 false false) (h2 : View w P pat2 2 0 false true) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_2_22001_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · cases x <;> cases y
    · exact case_2_22001_21200 h h1 h2 h3
    · exact case_2_22001_21201 h h1 h2 h3
    · exact case_2_22001_21210 h h1 h2 h3
    · exact case_2_22001_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_22001_22100 h h1 h2 h3
    · exact case_2_22001_22101 h h1 h2 h3
    · exact case_2_22001_22110 h h1 h2 h3
    · exact case_2_22001_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_22001_31200 h h1 h2 h3
    · exact case_2_22001_31201 h h1 h2 h3
    · exact case_2_22001_31210 h h1 h2 h3
    · exact case_2_22001_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_22001_32100 h h1 h2 h3
    · exact case_2_22001_32101 h h1 h2 h3
    · exact case_2_22001_32110 h h1 h2 h3
    · exact case_2_22001_32111 h h1 h2 h3

theorem row_2_30200 (h : First w P)
    (n1 : NoView w P pat1)
    (h1 : View w P pat2 0 1 false false) (h2 : View w P pat3 0 2 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_2_30200_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · cases x <;> cases y
    · exact case_2_30200_21200 h h1 h2 h3
    · exact case_2_30200_21201 h h1 h2 h3
    · exact case_2_30200_21210 h h1 h2 h3
    · exact case_2_30200_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_30200_22100 h h1 h2 h3
    · exact case_2_30200_22101 h h1 h2 h3
    · exact case_2_30200_22110 h h1 h2 h3
    · exact case_2_30200_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_30200_31200 h h1 h2 h3
    · exact case_2_30200_31201 h h1 h2 h3
    · exact case_2_30200_31210 h h1 h2 h3
    · exact case_2_30200_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_30200_32100 h h1 h2 h3
    · exact case_2_30200_32101 h h1 h2 h3
    · exact case_2_30200_32110 h h1 h2 h3
    · exact case_2_30200_32111 h h1 h2 h3

theorem row_2_30210 (h : First w P)
    (n1 : NoView w P pat1)
    (h1 : View w P pat2 0 1 false false) (h2 : View w P pat3 0 2 true false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_2_30210_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · cases x <;> cases y
    · exact case_2_30210_21200 h h1 h2 h3
    · exact case_2_30210_21201 h h1 h2 h3
    · exact case_2_30210_21210 h h1 h2 h3
    · exact case_2_30210_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_30210_22100 h h1 h2 h3
    · exact case_2_30210_22101 h h1 h2 h3
    · exact case_2_30210_22110 h h1 h2 h3
    · exact case_2_30210_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_30210_31200 h h1 h2 h3
    · exact case_2_30210_31201 h h1 h2 h3
    · exact case_2_30210_31210 h h1 h2 h3
    · exact case_2_30210_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_30210_32100 h h1 h2 h3
    · exact case_2_30210_32101 h h1 h2 h3
    · exact case_2_30210_32110 h h1 h2 h3
    · exact case_2_30210_32111 h h1 h2 h3

theorem row_2_32000 (h : First w P)
    (n1 : NoView w P pat1)
    (h1 : View w P pat2 0 1 false false) (h2 : View w P pat3 2 0 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_2_32000_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · cases x <;> cases y
    · exact case_2_32000_21200 h h1 h2 h3
    · exact case_2_32000_21201 h h1 h2 h3
    · exact case_2_32000_21210 h h1 h2 h3
    · exact case_2_32000_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_32000_22100 h h1 h2 h3
    · exact case_2_32000_22101 h h1 h2 h3
    · exact case_2_32000_22110 h h1 h2 h3
    · exact case_2_32000_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_32000_31200 h h1 h2 h3
    · exact case_2_32000_31201 h h1 h2 h3
    · exact case_2_32000_31210 h h1 h2 h3
    · exact case_2_32000_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_32000_32100 h h1 h2 h3
    · exact case_2_32000_32101 h h1 h2 h3
    · exact case_2_32000_32110 h h1 h2 h3
    · exact case_2_32000_32111 h h1 h2 h3

theorem row_2_32001 (h : First w P)
    (n1 : NoView w P pat1)
    (h1 : View w P pat2 0 1 false false) (h2 : View w P pat3 2 0 false true) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_2_32001_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · cases x <;> cases y
    · exact case_2_32001_21200 h h1 h2 h3
    · exact case_2_32001_21201 h h1 h2 h3
    · exact case_2_32001_21210 h h1 h2 h3
    · exact case_2_32001_21211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_32001_22100 h h1 h2 h3
    · exact case_2_32001_22101 h h1 h2 h3
    · exact case_2_32001_22110 h h1 h2 h3
    · exact case_2_32001_22111 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_32001_31200 h h1 h2 h3
    · exact case_2_32001_31201 h h1 h2 h3
    · exact case_2_32001_31210 h h1 h2 h3
    · exact case_2_32001_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_2_32001_32100 h h1 h2 h3
    · exact case_2_32001_32101 h h1 h2 h3
    · exact case_2_32001_32110 h h1 h2 h3
    · exact case_2_32001_32111 h h1 h2 h3

theorem row_2_g (h : First w P)
    (n1 : NoView w P pat1)
    (h1 : View w P pat2 0 1 false false) (h2 : View w P pat0 0 2 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_2_g_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · obtain ⟨P', h', hv⟩ := h.exchange y
    have h1' := (hv pat2 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat0 0 2 false false (by decide)).2 (view_pat0 h2 _ _)
    have h3' := (hv pat2 1 2 x false (by decide)).2 (by simpa using h3)
    cases x
    · exact case_2_g_21200 h' h1' h2' h3'
    · exact case_2_g_21210 h' h1' h2' h3'
  · obtain ⟨P', h', hv⟩ := h.exchange x
    have h1' := (hv pat2 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat0 0 2 false false (by decide)).2 (view_pat0 h2 _ _)
    have h3' := (hv pat2 2 1 false y (by decide)).2 (by simpa using h3)
    cases y
    · exact case_2_g_22100 h' h1' h2' h3'
    · exact case_2_g_22101 h' h1' h2' h3'
  · obtain ⟨P', h', hv⟩ := h.exchange y
    have h1' := (hv pat2 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat0 0 2 false false (by decide)).2 (view_pat0 h2 _ _)
    have h3' := (hv pat3 1 2 x false (by decide)).2 (by simpa using h3)
    cases x
    · exact case_2_g_31200 h' h1' h2' h3'
    · exact case_2_g_31210 h' h1' h2' h3'
  · obtain ⟨P', h', hv⟩ := h.exchange x
    have h1' := (hv pat2 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat0 0 2 false false (by decide)).2 (view_pat0 h2 _ _)
    have h3' := (hv pat3 2 1 false y (by decide)).2 (by simpa using h3)
    cases y
    · exact case_2_g_32100 h' h1' h2' h3'
    · exact case_2_g_32101 h' h1' h2' h3'

theorem core2 (h : First w P)
    (n1 : NoView w P pat1)
    (h1 : View w P pat2 0 1 false false) : False := by
  rcases h.pairState (r := 0) (c := 2) (by decide) with
      h2 | ⟨x, y, h2⟩ | ⟨x, y, h2⟩ | ⟨x, y, h2⟩ | ⟨x, y, h2⟩ | ⟨x, y, h2⟩ | ⟨x, y, h2⟩
  · exact row_2_g h n1 h1 h2
  · exact absurd h2 (n1 _ _ _ _ (by decide))
  · exact absurd h2 (n1 _ _ _ _ (by decide))
  · obtain ⟨P', h', hv⟩ := h.exchange y
    have n1' : NoView w P' pat1 := fun r c x y hrc hu =>
      n1 _ _ _ _ hrc ((hv pat1 r c x y hrc).1 hu)
    have h1' := (hv pat2 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat2 0 2 x false (by decide)).2 (by simpa using h2)
    cases x
    · exact row_2_20200 h' n1' h1' h2'
    · exact row_2_20210 h' n1' h1' h2'
  · obtain ⟨P', h', hv⟩ := h.exchange x
    have n1' : NoView w P' pat1 := fun r c x y hrc hu =>
      n1 _ _ _ _ hrc ((hv pat1 r c x y hrc).1 hu)
    have h1' := (hv pat2 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat2 2 0 false y (by decide)).2 (by simpa using h2)
    cases y
    · exact row_2_22000 h' n1' h1' h2'
    · exact row_2_22001 h' n1' h1' h2'
  · obtain ⟨P', h', hv⟩ := h.exchange y
    have n1' : NoView w P' pat1 := fun r c x y hrc hu =>
      n1 _ _ _ _ hrc ((hv pat1 r c x y hrc).1 hu)
    have h1' := (hv pat2 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat3 0 2 x false (by decide)).2 (by simpa using h2)
    cases x
    · exact row_2_30200 h' n1' h1' h2'
    · exact row_2_30210 h' n1' h1' h2'
  · obtain ⟨P', h', hv⟩ := h.exchange x
    have n1' : NoView w P' pat1 := fun r c x y hrc hu =>
      n1 _ _ _ _ hrc ((hv pat1 r c x y hrc).1 hu)
    have h1' := (hv pat2 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat3 2 0 false y (by decide)).2 (by simpa using h2)
    cases y
    · exact row_2_32000 h' n1' h1' h2'
    · exact row_2_32001 h' n1' h1' h2'

theorem row_3_30200 (h : First w P)
    (n1 : NoView w P pat1)
    (n2 : NoView w P pat2)
    (h1 : View w P pat3 0 1 false false) (h2 : View w P pat3 0 2 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_3_30200_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n2 _ _ _ _ (by decide))
  · exact absurd h3 (n2 _ _ _ _ (by decide))
  · cases x <;> cases y
    · exact case_3_30200_31200 h h1 h2 h3
    · exact case_3_30200_31201 h h1 h2 h3
    · exact case_3_30200_31210 h h1 h2 h3
    · exact case_3_30200_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_3_30200_32100 h h1 h2 h3
    · exact case_3_30200_32101 h h1 h2 h3
    · exact case_3_30200_32110 h h1 h2 h3
    · exact case_3_30200_32111 h h1 h2 h3

theorem row_3_30210 (h : First w P)
    (n1 : NoView w P pat1)
    (n2 : NoView w P pat2)
    (h1 : View w P pat3 0 1 false false) (h2 : View w P pat3 0 2 true false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_3_30210_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n2 _ _ _ _ (by decide))
  · exact absurd h3 (n2 _ _ _ _ (by decide))
  · cases x <;> cases y
    · exact case_3_30210_31200 h h1 h2 h3
    · exact case_3_30210_31201 h h1 h2 h3
    · exact case_3_30210_31210 h h1 h2 h3
    · exact case_3_30210_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_3_30210_32100 h h1 h2 h3
    · exact case_3_30210_32101 h h1 h2 h3
    · exact case_3_30210_32110 h h1 h2 h3
    · exact case_3_30210_32111 h h1 h2 h3

theorem row_3_32000 (h : First w P)
    (n1 : NoView w P pat1)
    (n2 : NoView w P pat2)
    (h1 : View w P pat3 0 1 false false) (h2 : View w P pat3 2 0 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_3_32000_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n2 _ _ _ _ (by decide))
  · exact absurd h3 (n2 _ _ _ _ (by decide))
  · cases x <;> cases y
    · exact case_3_32000_31200 h h1 h2 h3
    · exact case_3_32000_31201 h h1 h2 h3
    · exact case_3_32000_31210 h h1 h2 h3
    · exact case_3_32000_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_3_32000_32100 h h1 h2 h3
    · exact case_3_32000_32101 h h1 h2 h3
    · exact case_3_32000_32110 h h1 h2 h3
    · exact case_3_32000_32111 h h1 h2 h3

theorem row_3_32001 (h : First w P)
    (n1 : NoView w P pat1)
    (n2 : NoView w P pat2)
    (h1 : View w P pat3 0 1 false false) (h2 : View w P pat3 2 0 false true) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_3_32001_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n2 _ _ _ _ (by decide))
  · exact absurd h3 (n2 _ _ _ _ (by decide))
  · cases x <;> cases y
    · exact case_3_32001_31200 h h1 h2 h3
    · exact case_3_32001_31201 h h1 h2 h3
    · exact case_3_32001_31210 h h1 h2 h3
    · exact case_3_32001_31211 h h1 h2 h3
  · cases x <;> cases y
    · exact case_3_32001_32100 h h1 h2 h3
    · exact case_3_32001_32101 h h1 h2 h3
    · exact case_3_32001_32110 h h1 h2 h3
    · exact case_3_32001_32111 h h1 h2 h3

theorem row_3_g (h : First w P)
    (n1 : NoView w P pat1)
    (n2 : NoView w P pat2)
    (h1 : View w P pat3 0 1 false false) (h2 : View w P pat0 0 2 false false) :
    False := by
  rcases h.pairState (r := 1) (c := 2) (by decide) with
      h3 | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩ | ⟨x, y, h3⟩
  · exact case_3_g_g h h1 h2 h3
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n1 _ _ _ _ (by decide))
  · exact absurd h3 (n2 _ _ _ _ (by decide))
  · exact absurd h3 (n2 _ _ _ _ (by decide))
  · obtain ⟨P', h', hv⟩ := h.exchange y
    have h1' := (hv pat3 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat0 0 2 false false (by decide)).2 (view_pat0 h2 _ _)
    have h3' := (hv pat3 1 2 x false (by decide)).2 (by simpa using h3)
    cases x
    · exact case_3_g_31200 h' h1' h2' h3'
    · exact case_3_g_31210 h' h1' h2' h3'
  · obtain ⟨P', h', hv⟩ := h.exchange x
    have h1' := (hv pat3 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat0 0 2 false false (by decide)).2 (view_pat0 h2 _ _)
    have h3' := (hv pat3 2 1 false y (by decide)).2 (by simpa using h3)
    cases y
    · exact case_3_g_32100 h' h1' h2' h3'
    · exact case_3_g_32101 h' h1' h2' h3'

theorem core3 (h : First w P)
    (n1 : NoView w P pat1)
    (n2 : NoView w P pat2)
    (h1 : View w P pat3 0 1 false false) : False := by
  rcases h.pairState (r := 0) (c := 2) (by decide) with
      h2 | ⟨x, y, h2⟩ | ⟨x, y, h2⟩ | ⟨x, y, h2⟩ | ⟨x, y, h2⟩ | ⟨x, y, h2⟩ | ⟨x, y, h2⟩
  · exact row_3_g h n1 n2 h1 h2
  · exact absurd h2 (n1 _ _ _ _ (by decide))
  · exact absurd h2 (n1 _ _ _ _ (by decide))
  · exact absurd h2 (n2 _ _ _ _ (by decide))
  · exact absurd h2 (n2 _ _ _ _ (by decide))
  · obtain ⟨P', h', hv⟩ := h.exchange y
    have n1' : NoView w P' pat1 := fun r c x y hrc hu =>
      n1 _ _ _ _ hrc ((hv pat1 r c x y hrc).1 hu)
    have n2' : NoView w P' pat2 := fun r c x y hrc hu =>
      n2 _ _ _ _ hrc ((hv pat2 r c x y hrc).1 hu)
    have h1' := (hv pat3 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat3 0 2 x false (by decide)).2 (by simpa using h2)
    cases x
    · exact row_3_30200 h' n1' n2' h1' h2'
    · exact row_3_30210 h' n1' n2' h1' h2'
  · obtain ⟨P', h', hv⟩ := h.exchange x
    have n1' : NoView w P' pat1 := fun r c x y hrc hu =>
      n1 _ _ _ _ hrc ((hv pat1 r c x y hrc).1 hu)
    have n2' : NoView w P' pat2 := fun r c x y hrc hu =>
      n2 _ _ _ _ hrc ((hv pat2 r c x y hrc).1 hu)
    have h1' := (hv pat3 0 1 false false (by decide)).2 (by simpa using h1)
    have h2' := (hv pat3 2 0 false y (by decide)).2 (by simpa using h2)
    cases y
    · exact row_3_32000 h' n1' n2' h1' h2'
    · exact row_3_32001 h' n1' n2' h1' h2'

/-- No items are without a good allocation. -/
theorem not_first (h : First w P) : False := by
  by_cases h1 : ∃ r c x y, r ≠ c ∧ View w P pat1 r c x y
  · obtain ⟨r, c, x, y, hrc, hl⟩ := h1
    obtain ⟨w', P', h', hl', hv⟩ := h.normalize hrc hl
    exact core1 h' hl'
  by_cases h2 : ∃ r c x y, r ≠ c ∧ View w P pat2 r c x y
  · obtain ⟨r, c, x, y, hrc, hl⟩ := h2
    obtain ⟨w', P', h', hl', hv⟩ := h.normalize hrc hl
    exact core2 h'
      (fun r c x y hrc hu => h1 (hv _ _ _ _ _ hrc hu)) hl'
  by_cases h3 : ∃ r c x y, r ≠ c ∧ View w P pat3 r c x y
  · obtain ⟨r, c, x, y, hrc, hl⟩ := h3
    obtain ⟨w', P', h', hl', hv⟩ := h.normalize hrc hl
    exact core3 h'
      (fun r c x y hrc hu => h1 (hv _ _ _ _ _ hrc hu))
      (fun r c x y hrc hu => h2 (hv _ _ _ _ _ hrc hu)) hl'
  have gen (r c : Fin 3) (hrc : r ≠ c) : View w P pat0 r c false false := by
    rcases h.pairState hrc with g | ⟨x, y, g⟩ | ⟨x, y, g⟩ | ⟨x, y, g⟩ | ⟨x, y, g⟩ | ⟨x, y, g⟩ | ⟨x, y, g⟩
    · exact g
    · exact absurd ⟨_, _, _, _, hrc, g⟩ h1
    · exact absurd ⟨_, _, _, _, hrc.symm, g⟩ h1
    · exact absurd ⟨_, _, _, _, hrc, g⟩ h2
    · exact absurd ⟨_, _, _, _, hrc.symm, g⟩ h2
    · exact absurd ⟨_, _, _, _, hrc, g⟩ h3
    · exact absurd ⟨_, _, _, _, hrc.symm, g⟩ h3
  exact case_gen h (gen 0 1 (by decide)) (gen 0 2 (by decide)) (gen 1 2 (by decide))

end LoopGT.MaximinShare.MmsThreeAgentsGoodsUpper1Over25
