module

public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousL2

/-!
# Calibration of the challenge `proportional_unanimous_l2`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/budget_aggregation/challenges/proportional_unanimous_l2/calibration.json` lists names one
`Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only.

The targets test the parts of `stmt`: `environmentClass` (`Stmt_witness`, `Stmt_range`,
`Stmt_euclideanOnly`, `Stmt_distanceFormula`), `IsDesired` (`Stmt_exactProportions`,
`Stmt_threeProperties`, `Stmt_weakVersions`, `Stmt_anyFunction`, `Stmt_twoProjects`,
`Stmt_strongerVersions`) and the whole (`Stmt_everyPair`).

No target says whether an environment of `environmentClass` has a desired mechanism: that is the
question. `IsDesired` is defined for every environment, so a target that needs a desired mechanism
takes it in another one: with two projects, or with the norm of `box`.

Voters and projects are numbered from `0`, and `e_j` is `unitDivision j`.

## The mechanisms

* The *box median* `B` of two reports on three projects, for the norm `max(|v_0|, |v_1|)`:
  `B(p, p')` is the division `q` for which `q_0` is the median of `p_0, p'_0, 1/2`, and `q_1` the
  median of `p_1, p'_1, 1/2`. It is the coordinate-wise median of three divisions, `p`, `p'` and
  `(1/2, 1/2, 0)`. It is a division: at least two of the three have a share `0` of at least `q_0`,
  and at least two a share `1` of at least `q_1`, so one has both and `q_0 + q_1 ≤ 1`. It is
  strategy-proof, since a voter cannot move either median closer to her own value; unanimous, since
  the median of `x, x, y` is `x`; and proportional, since the median of `0, 1, 1/2` is `1/2`.
* The *changed box median* `B'`: it selects `(1/2, 1/2, 0)` at the one profile `(p*, e_0)`, where
  `p* = (0, 1/4, 3/4)`, and `B` everywhere else; there `B` selects `(1/2, 1/4, 1/4)`. It is still
  strategy-proof. No voter gains by a report that leads to `(p*, e_0)`: in each coordinate `B` is
  between her own value and `1/2`. And at `(p*, e_0)` no voter gains by another report: both are at
  distance `1/2`, and by reporting otherwise voter `0` gets a share `0` of at least `1/2`, and voter
  `1` one of at most `1/2`. The profile `(p*, e_0)` is not single-minded, and its two reports
  differ, so `B'` is unanimous and proportional as `B` is.
* The *rotated median* `R` of two reports on three projects, for the `ℓ_2` norm: `R(p, p')` is the
  division `q` for which `q_2` is the median of `p_2, p'_2, 1/3`, and `q_0 - q_1` is the median of
  `p_0 - p_1, p'_0 - p'_1, 0`. It is the median of `p`, `p'` and `(1/3, 1/3, 1/3)` in an orthogonal
  system: the squared `ℓ_2` distance is `(3/2) Δs² + (1/2) Δt²` with `s = q_2` and `t = q_0 - q_1`.
  It is a division, by the argument for `B` applied to `s + t ≤ 1` and to `s - t ≤ 1`, and it is
  strategy-proof and unanimous like `B`.

## Sources

* [BXL27] X. Bai, G. Xu and W. Li, as cited in the challenge: Corollaries 1 and 3, for
  `Stmt_strongerVersions`.
* [BBGPSS26] X. Bei, F. Brandt, M. Greger, J. Peters, E. Segal-Halevi and W. Suksompong,
  *Individual fairness in budget aggregation*, https://arxiv.org/abs/2608.01228v1, 2026,
  Theorem 4.6, for `Stmt_twoProjects`.
* [FPPV21] R. Freeman, D. M. Pennock, D. Peters and J. Wortman Vaughan, as cited in the challenge:
  Proposition 3.2, for `Stmt_twoProjects`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousL2.Calibration

open LoopGT.BudgetAggregation

/-! ## The environments -/

/-- The environment with `n` voters, `m` projects and the `ℓ_2` norm: Mathlib's norm of
`EuclideanSpace ℝ (Fin m)`, restricted to the differences of divisions. -/
abbrev euclidean (n m : ℕ) : Environment where
  numVoters := n
  numProjects := m
  norm := (normSeminorm ℝ (EuclideanSpace ℝ (Fin m))).comp
    ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ (diffSpace m).subtype)

/-- The environment with two voters, three projects and the norm `max(|v_0|, |v_1|)`: Mathlib's
norm of `ℝ × ℝ`, the maximum norm, at `(v_0, v_1)`. It is a norm on the differences of divisions,
since there `v_2 = -(v_0 + v_1)`. -/
abbrev box : Environment where
  numVoters := 2
  numProjects := 3
  norm := (normSeminorm ℝ (ℝ × ℝ)).comp
    (((LinearMap.proj (0 : Fin 3)).prod (LinearMap.proj (1 : Fin 3))) ∘ₗ (diffSpace 3).subtype)

/-- The squared `ℓ_2` distance `∑_j (p_j - q_j)²` of two divisions, written out. -/
def sqDist {m : ℕ} (p q : Division m) : ℝ :=
  ∑ j, (p.share j - q.share j) ^ 2

/-! ## Two properties that the question does not name -/

/-- The mechanism is neutral ([FPPV21], Section 2): if the projects are permuted in all reports,
they are permuted in the outcome in the same way. -/
def Neutral (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ (σ : Equiv.Perm (Fin E.numProjects)) (P Q : E.Profile),
    (∀ i j, (Q i).share j = (P i).share (σ j)) → ∀ j, (A Q).share j = (A P).share (σ j)

/-- The mechanism is continuous as a function of the shares of all reports, written out with `ε` and
`δ`. -/
def ContinuousInShares (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ P : E.Profile, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ Q : E.Profile,
    (∀ i j, |(Q i).share j - (P i).share j| < δ) → ∀ j, |(A Q).share j - (A P).share j| < ε

/-! ## The environments of the question -/

/-- `witness`: the class that `stmt` quantifies over has a valid instance, the `ℓ_2` environment
with two voters and three projects, the smallest pair of the question. -/
def Stmt_witness : Prop :=
  family.valid (euclidean 2 3) ∧ environmentClass (euclidean 2 3)

/-- `distinguish`, misreading 4: a wrong range of `n` and `m`. The `ℓ_2` environment is in the
class exactly if `n ≥ 2` and `m ≥ 3`. So `(n, m) = (2, 3)`, `(3, 3)` and `(2, 4)` are in it, and
`(2, 2)` and `(1, 3)` are not. Misread forms that make it false: `m ≥ 4` and `n ≥ 3`, or `n ≥ 3`
alone (at `(2, 3)`); one pair `(2, 3)` only (at `(3, 3)`); no bounds (at `(2, 2)` and `(1, 3)`);
`n` and `m` exchanged (at `(2, 3)`). -/
def Stmt_range : Prop :=
  ∀ n m : ℕ, environmentClass (euclidean n m) ↔ 2 ≤ n ∧ 3 ≤ m

/-- `distinguish`, misreading 2: another class of norms. In each environment of the class any two
unit divisions are at distance `√2`. And there are valid environments with two voters and three
projects outside the class: one with the `ℓ_3` norm, which is strictly convex (distance
`2^(1/3)`), and one with the `ℓ_1` norm (distance `2`). Misread forms that make it false:
`E.StrictlyConvex`, or `E.IsLp p` for some `p > 1` (at the `ℓ_3` norm); no condition on the norm
(at both). -/
def Stmt_euclideanOnly : Prop :=
  (∀ E : Environment, E.Valid → environmentClass E →
    ∀ j k : Fin E.numProjects, j ≠ k →
      E.disutility (unitDivision j) (unitDivision k) = Real.sqrt 2) ∧
    LoopGT.Witness family (fun E => E.IsLp 3 ∧ E.numVoters = 2 ∧ E.numProjects = 3 ∧
      E.StrictlyConvex ∧ ¬ environmentClass E) ∧
    LoopGT.Witness family (fun E => E.IsLp 1 ∧ E.numVoters = 2 ∧ E.numProjects = 3 ∧
      ¬ environmentClass E)

/-- `distinguish`, misreading 6: the `ℓ_2` norm written wrongly, as the norm of `Fin m → ℝ`, which
in Mathlib is the maximum norm, or with the exponent `1 / 2` of natural numbers, which is `0`. In
every environment of the class the squared disutility is `∑_j (p_j - q_j)²`; the class is not
empty; and a valid environment with two voters, three projects and the maximum norm is outside it.
Misread forms that make it false: the maximum norm (the squared distance of two unit divisions is
`1`, not `2`), and the exponent `0` (the class is empty). -/
def Stmt_distanceFormula : Prop :=
  (∀ E : Environment, E.Valid → environmentClass E →
    ∀ p q : Division E.numProjects, E.disutility p q ^ 2 = sqDist p q) ∧
    LoopGT.Witness family environmentClass ∧
    LoopGT.Witness family (fun E => (∀ v, E.norm v = ‖(v : Fin E.numProjects → ℝ)‖) ∧
      E.numVoters = 2 ∧ E.numProjects = 3 ∧ ¬ environmentClass E)

/-! ## The whole statement -/

/-- `distinguish`, misreading 1: a wrong quantifier over `(n, m)`. `stmt` holds if and only if for
all `n ≥ 2` and `m ≥ 3` some function `A` from the `n`-tuples of divisions to the divisions has the
three properties, written out here without the Setup's predicates:

* strategy-proof for the squared Euclidean distance; squaring changes no comparison of distances;
* unanimous;
* proportional: if each voter `i` gives everything to the project `c i`, then the project `j` gets
  the fraction of the voters with `c i = j`.

So `stmt` gives a mechanism for `(2, 3)` and one for `(3, 4)`, and it is refuted exactly by some
`n ≥ 2` and `m ≥ 3` for which there is none. Misread forms for which this equivalence has no proof
short of settling cases of the question: some pair has a mechanism (`Witness` for `Holds`), or no
refutation counts unless every pair has none. The same goes for a separate `∃ A` for each property
(misreading 5) and for any further property of `A` (misreading 8). -/
def Stmt_everyPair : Prop :=
  stmt ↔ ∀ n m : ℕ, 2 ≤ n → 3 ≤ m → ∃ A : (Fin n → Division m) → Division m,
    (∀ (P : Fin n → Division m) (i : Fin n) (r : Division m),
      sqDist (P i) (A P) ≤ sqDist (P i) (A (Function.update P i r))) ∧
    (∀ p : Division m, A (fun _ => p) = p) ∧
    ∀ (c : Fin n → Fin m) (j : Fin m), (A fun i => unitDivision (c i)).share j =
      ((Finset.univ.filter fun i => c i = j).card : ℝ) / (n : ℝ)

/-! ## The properties of a desired mechanism -/

/-- `distinguish`, misreading 3: proportionality weakened to sign proportionality or single-minded
positive share. With the `ℓ_2` norm, two voters and three projects some mechanism is strategy-proof
and unanimous and has both weaker properties, and still it is not desired: the rotated median `R`.
At `(e_0, e_2)` it selects `(1/3, 1/3, 1/3)`, where both voters' projects get a positive share and
no voter is at her worst distance, `√2`; proportionality asks for `(1/2, 0, 1/2)`. Misread forms
that make it false: `IsDesired` with `SignProportional` or with `SingleMindedPositiveShare`. -/
def Stmt_exactProportions : Prop :=
  ∃ A : (euclidean 2 3).Mechanism,
    (euclidean 2 3).StrategyProof A ∧ (euclidean 2 3).Unanimous A ∧
      (euclidean 2 3).SignProportional A ∧ (euclidean 2 3).SingleMindedPositiveShare A ∧
      ¬ IsDesired (euclidean 2 3) A

/-- `distinguish`, misreading 5: one of the three properties dropped. For each there is a mechanism
for the `ℓ_2` norm that has the other two and is not desired.

* Not proportional: the dictatorship of voter `0`, for two voters and three projects. At
  `(e_0, e_1)` it selects `e_0`.
* Not strategy-proof: the mean, for two voters and three projects. With `p_0 = (1/2, 1/2, 0)` and
  `p_1 = e_1` it selects `(1/4, 3/4, 0)`, and if voter `0` reports `e_0` it selects `p_0`.
* Not unanimous: for one voter and two projects, `e_0` if she gives at least half to project `0`,
  and `e_1` otherwise. She gets the nearer of the two. At `(1/3, 2/3)` it selects `e_1`.

Misread forms that make it false: `IsDesired` without `Proportional`, without `StrategyProof` or
without `Unanimous`. That the three are asked of one mechanism is in the form of `IsDesired`, and
in `Stmt_everyPair`. -/
def Stmt_threeProperties : Prop :=
  ((euclidean 2 3).StrategyProof (fun P => P (0 : Fin 2)) ∧
      (euclidean 2 3).Unanimous (fun P => P (0 : Fin 2)) ∧
      ¬ IsDesired (euclidean 2 3) (fun P => P (0 : Fin 2))) ∧
    (∃ A : (euclidean 2 3).Mechanism, (euclidean 2 3).Unanimous A ∧
      (euclidean 2 3).Proportional A ∧ ¬ IsDesired (euclidean 2 3) A) ∧
    ∃ A : (euclidean 1 2).Mechanism, (euclidean 1 2).StrategyProof A ∧
      (euclidean 1 2).Proportional A ∧ ¬ IsDesired (euclidean 1 2) A

/-- `distinguish`, misreading 7: Pareto efficiency in place of unanimity, or weak group
strategy-proofness in place of strategy-proofness. In the valid environment `box` some desired
mechanism has neither: the box median `B`. At `p = (1/4, 0, 3/4)` and `p' = (0, 1/4, 3/4)` it
selects `(1/4, 1/4, 1/2)`, at distance `1/4` from both reports. The division `(1/8, 1/8, 3/4)` is at
distance `1/8` from both, and it is the outcome if both report it. Misread forms that make it
false: `IsDesired` with `ParetoEfficient` for `Unanimous`, or with `WeaklyGroupStrategyProof` for
`StrategyProof`. -/
def Stmt_weakVersions : Prop :=
  box.Valid ∧ ∃ A : box.Mechanism,
    IsDesired box A ∧ ¬ box.ParetoEfficient A ∧ ¬ box.WeaklyGroupStrategyProof A

/-- `distinguish`, misreading 8: anonymity, neutrality or continuity added. In the valid environment
`box` some desired mechanism has none of them: the changed box median `B'`. At `(p*, e_0)` it
selects `(1/2, 1/2, 0)`.

* Not anonymous: at `(e_0, p*)` it selects `(1/2, 1/4, 1/4)`.
* Not neutral: with the projects `0` and `1` exchanged, the profile is `((1/4, 0, 3/4), e_1)`, where
  it selects `(1/4, 1/2, 1/4)`, and not `(1/2, 1/2, 0)` with the two exchanged.
* Not continuous: at `((0, 1/4 - t, 3/4 + t), e_0)`, for small `t > 0`, it selects
  `(1/2, 1/4 - t, 1/4 + t)`.

Misread forms that make it false: `IsDesired` with `Anonymous`, with neutrality or with continuity
as a fourth property. -/
def Stmt_anyFunction : Prop :=
  box.Valid ∧ ∃ A : box.Mechanism,
    IsDesired box A ∧ ¬ box.Anonymous A ∧ ¬ Neutral box A ∧ ¬ ContinuousInShares box A

/-! ## Known cases -/

/-- `known`, [BBGPSS26], Theorem 4.6, and [FPPV21], Proposition 3.2: with two projects the uniform
phantom mechanism is strategy-proof, Pareto efficient, hence unanimous, and proportional. Here for
two voters: the share of project `0` is the median of the two reported ones and `1/2`. -/
def Stmt_twoProjects : Prop :=
  ∃ A : (euclidean 2 2).Mechanism, IsDesired (euclidean 2 2) A

/-- `known`, [BXL27], Corollaries 1 and 3: with the `ℓ_2` norm, at least two voters and at least
three projects, no desired mechanism is Pareto efficient, and none is weakly group
strategy-proof. -/
def Stmt_strongerVersions : Prop :=
  ∀ n m : ℕ, 2 ≤ n → 3 ≤ m →
    (¬ ∃ A : (euclidean n m).Mechanism,
      IsDesired (euclidean n m) A ∧ (euclidean n m).ParetoEfficient A) ∧
    ¬ ∃ A : (euclidean n m).Mechanism,
      IsDesired (euclidean n m) A ∧ (euclidean n m).WeaklyGroupStrategyProof A

end LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousL2.Calibration
