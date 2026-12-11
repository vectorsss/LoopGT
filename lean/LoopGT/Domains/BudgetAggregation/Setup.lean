module

public import Mathlib
public import LoopGT.Core

/-!
# Domain `budget_aggregation`: Setup

Definitions only: the budget aggregation model of Section 2 of

  X. Bai, G. Xu and W. Li, *Strategy-proofness, Pareto efficiency, and sign proportionality in
  budget aggregation with strictly convex norm-induced preferences: An impossibility result*,
  Games and Economic Behavior 162 (2027) 104086, https://doi.org/10.1016/j.geb.2026.104086
  (cited below as [BXL27]),

with its Definitions 1 to 8, single-minded positive share (Section 2.1) and anonymity (footnote 2).

The model. There are `n` voters and `m` projects. A budget division is a point of the standard
simplex `Δ_m`. Every voter `i` has an ideal division `p_i`, her private information, and reports a
division. Her disutility from the division `q` is `‖p_i - q‖`, for one norm that is common to all
voters and known to the mechanism designer. A mechanism `A : Δ_m^n → Δ_m` maps every profile of
reports to one division. It is any function: deterministic, and not assumed continuous.

An instance of the domain is the environment `(n, m, ‖·‖)`, and a mechanism is a function on the
profiles of an environment. So a result about "a fixed common norm" is a result about one
environment, and a mechanism may depend on `n`, on `m` and on the norm.

Solution concept: strategy-proofness is truthful reporting as a (weakly) dominant strategy, that
is Definition 2. No equilibrium and no belief is involved.

The general model of Section 2 has any norm. Strict convexity of the norm, the hypothesis of every
theorem of [BXL27], is not a standing assumption but the condition `Environment.StrictlyConvex`.

Degenerate instances that `Environment.Valid` excludes, because the model of [BXL27] does not have
them (`domains/budget_aggregation/setup_review.md`):

* no voters and no projects: `N = [n]` and `M = [m]`, where `[k] = {1, ..., k}` "for every positive
  integer `k`";
* a seminorm that is not a norm, under which a voter would be indifferent between her ideal
  division and another one.

DRAFT until the review in `domains/budget_aggregation/setup_review.md` is complete. After the
review this file is sealed or listed in `FROZEN`.
-/

@[expose] public section

namespace LoopGT.BudgetAggregation

/-! ## Budget divisions -/

/-- A budget division among `m` projects, a point of the standard simplex
`Δ_m = {q ∈ ℝ^m_+ : ∑_j q_j = 1}` ([BXL27], Section 2). The projects are `Fin m`, numbered from
`0`. -/
@[ext]
structure Division (m : ℕ) where
  /-- `share j` is the fraction `q_j` of the budget assigned to the project `j`. -/
  share : Fin m → ℝ
  /-- `q_j ≥ 0`. -/
  share_nonneg : ∀ j, 0 ≤ share j
  /-- `∑_j q_j = 1`. -/
  sum_share : ∑ j, share j = 1

/-- The unit vector `e_j`, the division that assigns the whole budget to the project `j` ([BXL27],
before Definition 6). -/
def unitDivision {m : ℕ} (j : Fin m) : Division m where
  share := fun k => if k = j then 1 else 0
  share_nonneg := fun k => by split_ifs <;> norm_num
  sum_share := by simp

/-- The domain of the norm, "the linear space spanned by differences of feasible budget divisions"
([BXL27], Section 2). For `m ≥ 1` it is the space of the vectors of `ℝ^m` whose coordinates sum to
`0`. -/
def diffSpace (m : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ {v | ∃ p q : Division m, v = p.share - q.share}

/-- The difference `p - q` of two divisions, as a vector of `diffSpace m`. -/
def Division.diff {m : ℕ} (p q : Division m) : diffSpace m :=
  ⟨p.share - q.share, Submodule.subset_span ⟨p, q, rfl⟩⟩

/-! ## Environments -/

/-- An environment of [BXL27], Section 2: the number `n` of voters, the number `m` of projects and
the norm, which is common to all voters. The voters are `Fin n` and the projects `Fin m`, both
numbered from `0`.

The field `norm` is a `Seminorm` of Mathlib: `‖0‖ = 0`, `‖-v‖ = ‖v‖`, `‖v + w‖ ≤ ‖v‖ + ‖w‖` and
`‖a v‖ = |a| ‖v‖`. `Environment.Valid` adds that it is a norm. -/
structure Environment where
  /-- The number `n` of voters. -/
  numVoters : ℕ
  /-- The number `m` of projects. -/
  numProjects : ℕ
  /-- The norm `‖·‖` on the space spanned by the differences of divisions. -/
  norm : Seminorm ℝ (diffSpace numProjects)

namespace Environment

/-- The standing assumptions of [BXL27], Section 2. -/
structure Valid (E : Environment) : Prop where
  /-- There is at least one voter. -/
  numVoters_pos : 0 < E.numVoters
  /-- There is at least one project. -/
  numProjects_pos : 0 < E.numProjects
  /-- The seminorm is a norm: only the zero vector has norm `0`. -/
  norm_definite : ∀ v, E.norm v = 0 → v = 0

/-- The norm is strictly convex ([BXL27], Section 2): `‖(x + y) / 2‖ < 1` for every pair of
distinct unit vectors `x` and `y` in its domain. -/
def StrictlyConvex (E : Environment) : Prop :=
  ∀ x y, E.norm x = 1 → E.norm y = 1 → x ≠ y → E.norm ((1 / 2 : ℝ) • (x + y)) < 1

/-- The norm is the `ℓ_p` norm, `‖v‖ = (∑_j |v_j|^p)^(1/p)`, on its domain. [BXL27] uses it for
`1 < p < ∞`; the definition is meant for real `p ≥ 1`. -/
def IsLp (E : Environment) (p : ℝ) : Prop :=
  ∀ v, E.norm v = (∑ j, |v.1 j| ^ p) ^ (1 / p)

/-- A profile `P = (p_1, ..., p_n) ∈ Δ_m^n`: one division for every voter. It is both a profile of
ideal divisions and a profile of reports. -/
abbrev Profile (E : Environment) : Type := Fin E.numVoters → Division E.numProjects

/-- A budget aggregation mechanism `A : Δ_m^n → Δ_m` ([BXL27], Section 2). -/
abbrev Mechanism (E : Environment) : Type := E.Profile → Division E.numProjects

/-- The disutility `d(p, q) = ‖p - q‖` of a voter whose ideal division is `p` from the division
`q` ([BXL27], Section 2). -/
def disutility (E : Environment) (p q : Division E.numProjects) : ℝ :=
  E.norm (p.diff q)

/-! ## Efficiency and incentives -/

/-- The division `q` is Pareto efficient at the profile `P` ([BXL27], Definition 1): no division
`q'` has `d(p_i, q') ≤ d(p_i, q)` for every voter `i` and `d(p_i, q') < d(p_i, q)` for at least
one. -/
def IsParetoEfficientAt (E : Environment) (P : E.Profile) (q : Division E.numProjects) : Prop :=
  ¬ ∃ q', (∀ i, E.disutility (P i) q' ≤ E.disutility (P i) q) ∧
    ∃ i, E.disutility (P i) q' < E.disutility (P i) q

/-- The mechanism is Pareto efficient ([BXL27], Definition 1): `A(P)` is Pareto efficient at every
profile `P`. -/
def ParetoEfficient (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ P, E.IsParetoEfficientAt P (A P)

/-- The mechanism is strategy-proof ([BXL27], Definition 2): `d(p_i, A(P)) ≤ d(p_i, A(r, P_{-i}))`
for every profile `P`, every voter `i` and every report `r` of hers. -/
def StrategyProof (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ P i r, E.disutility (P i) (A P) ≤ E.disutility (P i) (A (Function.update P i r))

/-- The profile `(R_S, P_{-S})`: the voters in the coalition `S` report as in `R` and all others as
in `P`. Only the reports of `R` of the voters in `S` matter. -/
def jointReport (E : Environment) (P : E.Profile) (S : Finset (Fin E.numVoters))
    (R : E.Profile) : E.Profile :=
  fun i => if i ∈ S then R i else P i

/-- The mechanism is weakly group strategy-proof ([BXL27], Definition 3): for every profile `P`,
every nonempty coalition `S` and every joint report `R_S` of it, some voter `i ∈ S` has
`d(p_i, A(P)) ≤ d(p_i, A(R_S, P_{-S}))`. So no coalition can misreport so that every one of its
members is strictly better off. -/
def WeaklyGroupStrategyProof (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ (P : E.Profile) (S : Finset (Fin E.numVoters)) (R : E.Profile), S.Nonempty →
    ∃ i ∈ S, E.disutility (P i) (A P) ≤ E.disutility (P i) (A (E.jointReport P S R))

/-- The mechanism is unanimous ([BXL27], Definition 4): `A(p, ..., p) = p` for every division
`p`. -/
def Unanimous (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ p, A (fun _ => p) = p

/-- The mechanism is a dictatorship ([BXL27], Definition 5): there is one voter `D`, the same for
every profile, such that `A(P) = p_D` for every profile `P`. -/
def Dictatorship (E : Environment) (A : E.Mechanism) : Prop :=
  ∃ D, ∀ P, A P = P D

/-- The mechanism is anonymous ([BXL27], footnote 2): `A(p_{σ(1)}, ..., p_{σ(n)}) = A(P)` for every
profile `P` and every permutation `σ` of the voters. -/
def Anonymous (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ (P : E.Profile) (σ : Equiv.Perm (Fin E.numVoters)), A (fun i => P (σ i)) = A P

/-! ## Fairness -/

/-- The profile is single-minded ([BXL27], Definition 6): every voter `i` has `p_i = e_j` for some
project `j`. -/
def SingleMinded (E : Environment) (P : E.Profile) : Prop :=
  ∀ i, ∃ j, P i = unitDivision j

/-- The mechanism is proportional ([BXL27], Definition 7): `A(P)_j = (1/n) ∑_i p_{ij}` for every
single-minded profile `P` and every project `j`. -/
def Proportional (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ P, E.SingleMinded P → ∀ j, (A P).share j = 1 / (E.numVoters : ℝ) * ∑ i, (P i).share j

/-- The mechanism is sign proportional ([BXL27], Definition 8): for every single-minded profile `P`
and every project `j`, if `∑_i p_{ij} > 0` then `A(P)_j > 0`. -/
def SignProportional (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ P, E.SingleMinded P → ∀ j, 0 < ∑ i, (P i).share j → 0 < (A P).share j

/-- The mechanism satisfies single-minded positive share, SMPS ([BXL27], Section 2.1, after
Definition 8): `d(p_i, A(P)) < max_q d(p_i, q)` for every single-minded profile `P` and every
voter `i`, where the maximum is over all divisions.

It is stated without the maximum: some division `q` has `d(p_i, A(P)) < d(p_i, q)`. The two are
equivalent, because the maximum is attained: `d(p_i, ·)` is continuous and `Δ_m` is compact. -/
def SingleMindedPositiveShare (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ P, E.SingleMinded P → ∀ i, ∃ q, E.disutility (P i) (A P) < E.disutility (P i) q

end Environment

/-- The domain as a `Family`: the environments of [BXL27], Section 2, under the standing
assumptions `Environment.Valid`. -/
def family : LoopGT.Family where
  Inst := Environment
  valid := Environment.Valid

end LoopGT.BudgetAggregation
