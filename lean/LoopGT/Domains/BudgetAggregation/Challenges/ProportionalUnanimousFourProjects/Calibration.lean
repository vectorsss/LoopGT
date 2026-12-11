module

public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects

/-!
# Calibration of the challenge `proportional_unanimous_four_projects`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/budget_aggregation/challenges/proportional_unanimous_four_projects/calibration.json` lists
names one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only.

The targets test the parts of `stmt`: the classes `partOneClass` (`Stmt_witness`,
`Stmt_partOneRange`, `Stmt_nonVacuous`) and `partTwoClass` (`Stmt_witness`, `Stmt_symmetricNorm`,
`Stmt_partTwoRange`, `Stmt_nonVacuous`); the properties `IsProportionalRule` and
`IsAnonymousProportionalRule` (`Stmt_exactProportions`, `Stmt_anonymityPlace`, `Stmt_oneVoter`,
`Stmt_strongerVersions`, `Stmt_taxicabFourProjects`); and the whole (`Stmt_everyEvenNumber`,
`Stmt_everySymmetricNorm`, `Stmt_bothParts`).

No target says whether an environment of part 1 has a strategy-proof, unanimous and proportional
mechanism, or whether one of part 2 other than those with one voter or the `ℓ_1` norm has one of
part 2: that is the question. Part 2 is known for the `ℓ_1` norm ([FPPV21]), so
`Stmt_taxicabFourProjects` states it for two voters. A target that needs a mechanism elsewhere
takes it in an environment outside both classes: with two projects, or with the norm of `box`.

Voters and projects are numbered from `0`, and `e_j` is `unitDivision j`.

## The mechanisms

* The *rotated median* `R` of two reports on three projects, for the `ℓ_2` norm: `R(p, p')` is the
  division `q` for which `q_2` is the median of `p_2, p'_2, 1/3`, and `q_0 - q_1` the median of
  `p_0 - p_1, p'_0 - p'_1, 0`. It is strategy-proof, unanimous, sign proportional and anonymous,
  and at `(e_0, e_2)` it selects `(1/3, 1/3, 1/3)`, not `(1/2, 0, 1/2)`. It is the mechanism of
  `Stmt_exactProportions` of the calibration of `proportional_unanimous_l2_every_size`, where the
  first three properties are proved; it is anonymous because a median does not depend on the order
  of its arguments.
* The *phantom median* with two voters and two projects: the share of project `0` is the median of
  the two reported ones and `1/2`. It is the uniform phantom mechanism of [FPPV21] for `n = 2`:
  strategy-proof for `ℓ_2` ([BBGPSS26], Theorem 4.6), proportional ([FPPV21], Proposition 3.2),
  unanimous and anonymous. At `(e_1, (1/2, 1/2))` it gives `1/2` to project `0`, and the mean
  `1/4`.
* The *changed box median* `B'` with two voters, three projects and the norm `max(|v_0|, |v_1|)`
  of `box`: the coordinate-wise median of `p`, `p'` and `(1/2, 1/2, 0)` in the shares of projects
  `0` and `1`, except that at the one profile `(p*, e_0)`, `p* = (0, 1/4, 3/4)`, it selects
  `(1/2, 1/2, 0)`. It is strategy-proof, unanimous and proportional and not anonymous: at
  `(e_0, p*)` it selects `(1/2, 1/4, 1/4)`. It is the mechanism of `Stmt_anyFunction` of the
  calibration of `proportional_unanimous_l2_every_size`, where this is proved.
* The *report* of the one voter, `A(P) = p_0`, in any environment with one voter.

## Sources

* [BXL27] X. Bai, G. Xu and W. Li, as cited in the challenge: Corollaries 1 and 3, for
  `Stmt_strongerVersions`.
* [FPPV21] R. Freeman, D. M. Pennock, D. Peters and J. Wortman Vaughan, as cited in the challenge:
  Theorem 4.4, Sections 5.3 and 6, for `Stmt_taxicabFourProjects`; Proposition 3.2, for the phantom
  median.
* [BBGPSS26] X. Bei, F. Brandt, M. Greger, J. Peters, E. Segal-Halevi and W. Suksompong,
  *Individual fairness in budget aggregation*, https://arxiv.org/abs/2608.01228v1, 2026,
  Theorem 4.6, for the phantom median.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration

open LoopGT.BudgetAggregation

/-! ## The environments -/

/-- The environment with `n` voters, `m` projects and the `ℓ_2` norm: Mathlib's norm of
`EuclideanSpace ℝ (Fin m)`, restricted to the differences of divisions. It is the environment
`euclidean` of the calibration of `proportional_unanimous_l2_every_size`. -/
abbrev euclidean (n m : ℕ) : Environment where
  numVoters := n
  numProjects := m
  norm := (normSeminorm ℝ (EuclideanSpace ℝ (Fin m))).comp
    ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ (diffSpace m).subtype)

/-- The environment with `n` voters, `m` projects and the `ℓ_1` norm `∑_j |v_j|`: Mathlib's norm of
`PiLp 1`, restricted to the differences of divisions. -/
abbrev taxicab (n m : ℕ) : Environment where
  numVoters := n
  numProjects := m
  norm := (normSeminorm ℝ (PiLp 1 fun _ : Fin m => ℝ)).comp
    ((WithLp.linearEquiv 1 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ (diffSpace m).subtype)

/-- The environment with `n` voters, `m` projects and the `ℓ_∞` norm `max_j |v_j|`: Mathlib's norm
of `Fin m → ℝ`, which is the maximum norm, restricted to the differences of divisions. -/
abbrev maxNorm (n m : ℕ) : Environment where
  numVoters := n
  numProjects := m
  norm := (normSeminorm ℝ (Fin m → ℝ)).comp (diffSpace m).subtype

/-- The environment with `n` voters, four projects and the weighted maximum norm
`max(2 |v_k|, max_{j ≠ k} |v_j|)`: the maximum norm of `diag(w) v`, where `w_k = 2` and `w_j = 1`
for `j ≠ k`. It is a norm, since the weights are positive, and it is not symmetric. -/
abbrev weightedMax (n : ℕ) (k : Fin 4) : Environment where
  numVoters := n
  numProjects := 4
  norm := (normSeminorm ℝ (Fin 4 → ℝ)).comp
    ((Matrix.diagonal fun j => if j = k then (2 : ℝ) else 1).mulVecLin ∘ₗ (diffSpace 4).subtype)

/-- The environment with two voters, three projects and the norm `max(|v_0|, |v_1|)`: Mathlib's
norm of `ℝ × ℝ`, the maximum norm, at `(v_0, v_1)`. It is a norm on the differences of divisions,
since there `v_2 = -(v_0 + v_1)`. It is the environment `box` of the calibration of
`proportional_unanimous_l2_every_size`. -/
abbrev box : Environment where
  numVoters := 2
  numProjects := 3
  norm := (normSeminorm ℝ (ℝ × ℝ)).comp
    (((LinearMap.proj (0 : Fin 3)).prod (LinearMap.proj (1 : Fin 3))) ∘ₗ (diffSpace 3).subtype)

/-- The squared `ℓ_2` distance `∑_j (p_j - q_j)²` of two divisions, written out. -/
def sqDist {m : ℕ} (p q : Division m) : ℝ :=
  ∑ j, (p.share j - q.share j) ^ 2

/-- The profile of two voters and four projects in which voter `0` reports `e_a` and voter `1`
reports `e_b`. -/
def unitPair (a b : Fin 4) : Fin 2 → Division 4 :=
  ![unitDivision a, unitDivision b]

/-! ## The classes of the two parts -/

/-- `witness`: both classes that `stmt` quantifies over have a valid instance: the `ℓ_2`
environment with two voters and three projects for part 1, the smallest of its class, and the
`ℓ_∞` environment with one voter and four projects for part 2. -/
def Stmt_witness : Prop :=
  family.valid (euclidean 2 3) ∧ partOneClass (euclidean 2 3) ∧
    family.valid (maxNorm 1 4) ∧ partTwoClass (maxNorm 1 4)

/-- `distinguish`, misreading 3: part 1's condition admits the wrong environments. Among the `ℓ_2`
environments, those of `partOneClass` are exactly those with an even number `n ≥ 2` of voters and
three projects. So `(2, 3)` and `(4, 3)` are in it, and `(1, 3)`, `(3, 3)`, `(0, 3)` and `(2, 4)`
are not. And `(4, 3)` is valid.

Misread forms that make it false: every `n ≥ 2`, odd numbers included (at `(3, 3)`); `n` even
without `2 ≤ n` (at `(0, 3)`, which `Environment.Valid` excludes anyway); `m ≥ 3` in place of
`m = 3` (at `(2, 4)`, where the repository's claim `proportional_unanimous_l2_every_size_refutation`
has a mechanism, so that part 1 would be false). -/
def Stmt_partOneRange : Prop :=
  (∀ n m : ℕ, partOneClass (euclidean n m) ↔ (Even n ∧ 2 ≤ n ∧ m = 3)) ∧ (euclidean 4 3).Valid

/-- `distinguish`, misreading 4: "symmetric norm" read too broadly or too narrowly.

* The `ℓ_∞` environment with one voter and four projects is valid and in `partTwoClass`. Its norm
  is no `ℓ_p` norm with `p ≥ 1`, at `e_0 - e_1`, where it is `1` and the `ℓ_p` norm `2^(1/p)`. And
  it is not strictly convex: `e_0 - e_1` and `e_0 - e_2` have norm `1`, and so has their midpoint.
* For every project `k`, the weighted maximum norm with the weight `2` at `k` is a valid
  environment that is not in `partTwoClass`, though it is invariant under every permutation of the
  projects that fixes `k`, so under every transposition of two other projects. For `k = 0`:
  `v = e_1 - e_2` has norm `1`, and its image `w = e_0 - e_2` under the exchange of projects `0`
  and `1` has norm `2`.

Misread forms that make it false: `‖-v‖ = ‖v‖`, which every seminorm satisfies, or no condition
(second part); `∃ p ≥ 1, IsLp p` or strict convexity (first part); invariance under one fixed
transposition, or under the permutations that fix one project (second part, at a `k` that the
transposition fixes). -/
def Stmt_symmetricNorm : Prop :=
  (maxNorm 1 4).Valid ∧ partTwoClass (maxNorm 1 4) ∧
    (¬ ∃ p : ℝ, 1 ≤ p ∧ (maxNorm 1 4).IsLp p) ∧ ¬ (maxNorm 1 4).StrictlyConvex ∧
    ∀ k : Fin 4, (weightedMax 1 k).Valid ∧ ¬ partTwoClass (weightedMax 1 k) ∧
      ∀ (σ : Equiv.Perm (Fin 4)) (v w : diffSpace 4), σ k = k → (∀ j, w.1 j = v.1 (σ j)) →
        (weightedMax 1 k).norm w = (weightedMax 1 k).norm v

/-- `distinguish`, a misreading of mine: part 2's condition with the wrong number of projects, such
as `m ≥ 4`, `m ≥ 3` or none. The `ℓ_∞` and the `ℓ_2` norms are symmetric for every number of
projects, and their environments are in `partTwoClass` exactly when there are four projects. -/
def Stmt_partTwoRange : Prop :=
  ∀ n m : ℕ, (partTwoClass (maxNorm n m) ↔ m = 4) ∧ (partTwoClass (euclidean n m) ↔ m = 4)

/-- `distinguish`, misreading 8: a class that no valid environment meets, which would make a part
vacuous, such as a Euclidean norm written with an exponent `1 / 2` that is `0` in `ℕ`, or a
symmetry that no norm on four projects has. In every valid environment of `partOneClass` the
disutility is `√(∑_j (p_j - q_j)²)`, so in the `ℓ_2` environment with two voters and three projects
it is `√2` from `e_0` to `e_1`; and the `ℓ_2` environment with two voters and four projects is valid
and in `partTwoClass`. With `Stmt_witness`, both classes have members. -/
def Stmt_nonVacuous : Prop :=
  (∀ E : Environment, E.Valid → partOneClass E →
    ∀ p q : Division E.numProjects, E.disutility p q = Real.sqrt (sqDist p q)) ∧
    (euclidean 2 3).disutility (unitDivision 0) (unitDivision 1) = Real.sqrt 2 ∧
    (euclidean 2 4).Valid ∧ partTwoClass (euclidean 2 4)

/-! ## The properties of the mechanisms -/

/-- `distinguish`, misreading 5: proportionality weakened or miscomputed.

* In the `ℓ_∞` environment with two voters and four projects, every mechanism with part 2's
  property selects at `(e_0, e_1)` a division with `q_0 = 1/2` and `q_2 = 0`.
* With the `ℓ_2` norm, two voters and three projects, the rotated median is strategy-proof,
  unanimous, anonymous and sign proportional, and still it has neither property of the challenge.
* With the `ℓ_2` norm, two voters and two projects, the phantom median has part 2's property, and it
  is not the mean of the reports at some profile.

Misread forms that make it false: sign proportionality in place of proportionality (second part);
the count `|{i : p_i = e_k}| / n` divided in `ℕ`, which is `0` at `(e_0, e_1)`, so that no
mechanism has the property (third part); the mean demanded at every profile (third part). -/
def Stmt_exactProportions : Prop :=
  (∀ A : (maxNorm 2 4).Mechanism, IsAnonymousProportionalRule (maxNorm 2 4) A →
    (A (unitPair 0 1)).share 0 = 1 / 2 ∧ (A (unitPair 0 1)).share 2 = 0) ∧
    (∃ A : (euclidean 2 3).Mechanism,
      (euclidean 2 3).StrategyProof A ∧ (euclidean 2 3).Unanimous A ∧
        (euclidean 2 3).Anonymous A ∧ (euclidean 2 3).SignProportional A ∧
        ¬ IsProportionalRule (euclidean 2 3) A) ∧
    (∃ A : (euclidean 2 2).Mechanism, IsAnonymousProportionalRule (euclidean 2 2) A ∧
      ∃ (P : (euclidean 2 2).Profile) (j : Fin 2), (A P).share j ≠ 1 / 2 * ∑ i, (P i).share j)

/-- `distinguish`, misreading 6: anonymity in the wrong part.

* Part 2's property implies anonymity, in every environment.
* Part 1's property does not: in the valid environment `box`, the changed box median is
  strategy-proof, unanimous and proportional and not anonymous.
* `stmt` says that in the `ℓ_2` environment with two voters and three projects no mechanism at all,
  anonymous or not, is strategy-proof, unanimous and proportional.

Misread forms that make it false: part 2 without anonymity (first part); part 1 with anonymity in
`IsProportionalRule` (second part), or in `partOne` (third part, which then has no proof short of
the case `n = 2` of part 1 for mechanisms that are not anonymous). -/
def Stmt_anonymityPlace : Prop :=
  (∀ (E : Environment) (A : E.Mechanism), IsAnonymousProportionalRule E A → E.Anonymous A) ∧
    box.Valid ∧ (∃ A : box.Mechanism, IsProportionalRule box A ∧ ¬ box.Anonymous A) ∧
    (stmt → ∀ A : (euclidean 2 3).Mechanism, ¬ ((euclidean 2 3).StrategyProof A ∧
      (euclidean 2 3).Unanimous A ∧ (euclidean 2 3).Proportional A))

/-- `distinguish`, a misreading of mine: part 2's property is one that no mechanism has, such as
strategy-proofness with a strict inequality, so that part 2 is false for no reason of interest.
In every valid environment with one voter, the voter's report has part 2's property. -/
def Stmt_oneVoter : Prop :=
  ∀ E : Environment, E.Valid → E.numVoters = 1 → ∃ A : E.Mechanism, IsAnonymousProportionalRule E A

/-! ## The whole statement -/

/-- `distinguish`, misreading 1: part 1 for some even number of voters, not for every one. `stmt`
says that in the `ℓ_2` environment with four voters and three projects no mechanism is
strategy-proof, unanimous and proportional.

The existential reading, `∃ E, valid ∧ partOneClass E ∧ ∀ A, ¬ …`, is true by the case `n = 2`
alone. It does not make this target false: the case `n = 4` follows from the case `n = 2`, by
giving each of the two reports to two voters (a remark of the search of the literature, not
published). It makes it unprovable short of proving the case `n = 2` and this reduction. -/
def Stmt_everyEvenNumber : Prop :=
  stmt → ∀ A : (euclidean 4 3).Mechanism, ¬ ((euclidean 4 3).StrategyProof A ∧
    (euclidean 4 3).Unanimous A ∧ (euclidean 4 3).Proportional A)

/-- `distinguish`, misreading 2: part 2 for some number of voters or some symmetric norm, not for
every one. `stmt` says that in the `ℓ_∞` environment with three voters and four projects, and in the
`ℓ_2` one, some mechanism is strategy-proof, unanimous, anonymous and proportional. Under the
existential reading, which the `ℓ_2` environment with two voters and four projects satisfies, this
has no proof short of settling these cases of the question; the case of the `ℓ_∞` norm is left open
by [FPPV21], Section 7. -/
def Stmt_everySymmetricNorm : Prop :=
  stmt →
    (∃ A : (maxNorm 3 4).Mechanism, (maxNorm 3 4).StrategyProof A ∧ (maxNorm 3 4).Unanimous A ∧
      (maxNorm 3 4).Anonymous A ∧ (maxNorm 3 4).Proportional A) ∧
    ∃ A : (euclidean 3 4).Mechanism, (euclidean 3 4).StrategyProof A ∧
      (euclidean 3 4).Unanimous A ∧ (euclidean 3 4).Anonymous A ∧ (euclidean 3 4).Proportional A

/-- `distinguish`, misreading 7: the two parts joined wrongly, or the quantifiers of part 2 in the
wrong order. `stmt` holds if and only if both of these hold, written out here without the Setup's
predicates and the challenge's definitions:

1. for every even `n ≥ 2`, no function `A` from the `n`-tuples of divisions of three projects to
   the divisions is strategy-proof for the squared Euclidean distance (squaring changes no
   comparison of distances), unanimous, and proportional: if each voter `i` gives everything to
   the project `c i`, then the project `j` gets the fraction of the voters with `c i = j`;
2. for every `n ≥ 1` and every norm `N` on the differences of divisions of four projects that does
   not change when the coordinates are permuted, some function `A` from the `n`-tuples of divisions
   to the divisions is strategy-proof for `N`, unanimous, anonymous and proportional. `A` is chosen
   after `n` and `N`.

Misread forms for which this equivalence has no proof short of settling cases of the question: a
disjunction of the parts (direction `→`); one part dropped (the direction that needs it); one
mechanism for each `n` that works for every symmetric norm (direction `←`). -/
def Stmt_bothParts : Prop :=
  stmt ↔
    (∀ n : ℕ, Even n → 2 ≤ n → ¬ ∃ A : (Fin n → Division 3) → Division 3,
      (∀ (P : Fin n → Division 3) (i : Fin n) (r : Division 3),
        sqDist (P i) (A P) ≤ sqDist (P i) (A (Function.update P i r))) ∧
      (∀ p : Division 3, A (fun _ => p) = p) ∧
      ∀ (c : Fin n → Fin 3) (j : Fin 3), (A fun i => unitDivision (c i)).share j =
        ((Finset.univ.filter fun i => c i = j).card : ℝ) / (n : ℝ)) ∧
    (∀ (n : ℕ) (N : Seminorm ℝ (diffSpace 4)), 0 < n → (∀ v, N v = 0 → v = 0) →
      (∀ (σ : Equiv.Perm (Fin 4)) (v w : diffSpace 4), (∀ j, w.1 j = v.1 (σ j)) → N w = N v) →
      ∃ A : (Fin n → Division 4) → Division 4,
        (∀ (P : Fin n → Division 4) (i : Fin n) (r : Division 4),
          N ((P i).diff (A P)) ≤ N ((P i).diff (A (Function.update P i r)))) ∧
        (∀ p : Division 4, A (fun _ => p) = p) ∧
        (∀ (P : Fin n → Division 4) (σ : Equiv.Perm (Fin n)), A (fun i => P (σ i)) = A P) ∧
        ∀ (c : Fin n → Fin 4) (j : Fin 4), (A fun i => unitDivision (c i)).share j =
          ((Finset.univ.filter fun i => c i = j).card : ℝ) / (n : ℝ))

/-! ## Known cases -/

/-- `known`, [BXL27], Corollaries 1 and 3: with the `ℓ_2` norm, at least two voters and at least
three projects, no strategy-proof, unanimous and proportional mechanism is Pareto efficient, and
none is weakly group strategy-proof. This covers the environments of part 1, and the `ℓ_2`
environments of part 2 with `n ≥ 2`, where a mechanism with part 2's property must therefore be
neither. -/
def Stmt_strongerVersions : Prop :=
  ∀ n m : ℕ, 2 ≤ n → 3 ≤ m →
    (¬ ∃ A : (euclidean n m).Mechanism,
      IsProportionalRule (euclidean n m) A ∧ (euclidean n m).ParetoEfficient A) ∧
    ¬ ∃ A : (euclidean n m).Mechanism,
      IsProportionalRule (euclidean n m) A ∧ (euclidean n m).WeaklyGroupStrategyProof A

/-- `known`, [FPPV21], Theorem 4.4 and Sections 5.3 and 6: for the `ℓ_1` norm, a symmetric norm,
some moving phantom mechanism is incentive compatible, anonymous, proportional and range
respecting, hence unanimous, for every number of voters and projects. Here for two voters and four
projects: the `ℓ_1` environment is valid, its norm is the `ℓ_1` norm, it is in `partTwoClass`, and
it has a mechanism with part 2's property. -/
def Stmt_taxicabFourProjects : Prop :=
  (taxicab 2 4).Valid ∧ (taxicab 2 4).IsLp 1 ∧ partTwoClass (taxicab 2 4) ∧
    ∃ A : (taxicab 2 4).Mechanism, IsAnonymousProportionalRule (taxicab 2 4) A

end LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects.Calibration
