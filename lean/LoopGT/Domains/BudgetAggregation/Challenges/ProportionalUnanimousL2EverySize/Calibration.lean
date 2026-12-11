module

public import LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousL2EverySize

/-!
# Calibration of the challenge `proportional_unanimous_l2_every_size`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/budget_aggregation/challenges/proportional_unanimous_l2_every_size/calibration.json` lists
names one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only.

The targets test the parts of `stmt`: `environmentClass` (`Stmt_witness`, `Stmt_range`,
`Stmt_euclideanOnly`), `IsCounterexample` (`Stmt_weakVersions`, `Stmt_anyFunction`,
`Stmt_exactProportions`, `Stmt_everyReport`, `Stmt_everyDivision`, `Stmt_notTheMean`,
`Stmt_twoProjects`, `Stmt_strongerVersions`) and the whole (`Stmt_everyPair`).

No target says whether a valid environment of `environmentClass` has a counterexample: that is the
question. `IsCounterexample` is defined for every environment, so a target that needs a
counterexample takes it in another one: with one voter, with two projects, or with the norm of
`box`.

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
* The *first mixed report* `F` of two reports on three projects: the report of voter `0` if it is
  no unit division; else the report of voter `1` if that is none; else the mean of the two.
* The *phantom median* with two voters and two projects: the share of project `0` is the median of
  the two reported ones and `1/2`.

## Sources

* [BXL27] X. Bai, G. Xu and W. Li, as cited in the challenge: Corollaries 1 and 3, for
  `Stmt_strongerVersions`.
* [BBGPSS26] X. Bei, F. Brandt, M. Greger, J. Peters, E. Segal-Halevi and W. Suksompong,
  *Individual fairness in budget aggregation*, https://arxiv.org/abs/2608.01228v1, 2026,
  Theorem 4.6, for `Stmt_twoProjects`.
* [FPPV21] R. Freeman, D. M. Pennock, D. Peters and J. Wortman Vaughan, as cited in the challenge:
  Proposition 3.2, for `Stmt_twoProjects`, and the definitions of neutrality and continuity.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousL2EverySize.Calibration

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

/-! ## Two properties that the question does not assume -/

/-- The mechanism is neutral ([FPPV21], Section 2): if the projects are permuted in all reports,
they are permuted in the outcome in the same way. -/
def Neutral (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ (σ : Equiv.Perm (Fin E.numProjects)) (P Q : E.Profile),
    (∀ i j, (Q i).share j = (P i).share (σ j)) → ∀ j, (A Q).share j = (A P).share (σ j)

/-- The mechanism is continuous ([FPPV21], Section 2) as a function of the shares of all reports,
written out with `ε` and `δ`. -/
def ContinuousInShares (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ P : E.Profile, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ Q : E.Profile,
    (∀ i j, |(Q i).share j - (P i).share j| < δ) → ∀ j, |(A Q).share j - (A P).share j| < ε

/-! ## The environments of the question -/

/-- `witness`: the class that `stmt` quantifies over has a valid instance, the `ℓ_2` environment
with two voters and three projects, the smallest pair of the question. -/
def Stmt_witness : Prop :=
  family.valid (euclidean 2 3) ∧ environmentClass (euclidean 2 3)

/-- `distinguish`, misreading 4: a wrong range of `n` and `m`.

* Inside and outside: the `ℓ_2` environment is valid and in the class exactly if `n ≥ 2` and
  `m ≥ 3`. So `(n, m) = (2, 3)`, `(2, 4)` and `(3, 3)` are in it, and `(1, 3)` and `(2, 2)` are not.
* Why one voter is excluded: for one voter and three projects her report is a counterexample. For
  two projects there is one too, `Stmt_twoProjects`. So a class with either of them would make
  `stmt` false for no reason of interest.

Misread forms that make it false: `1 ≤ n`, `2 ≤ m` or no bounds (at `(1, 3)` or `(2, 2)`); only
`(2, 3)` (at `(3, 3)`); `n ≥ 3` or `m > 3` (at `(2, 3)`); `n` and `m` exchanged (at `(2, 3)`); a
class that is empty. -/
def Stmt_range : Prop :=
  (∀ n m : ℕ, ((euclidean n m).Valid ∧ environmentClass (euclidean n m)) ↔ (2 ≤ n ∧ 3 ≤ m)) ∧
    (euclidean 1 3).Valid ∧ IsCounterexample (euclidean 1 3) (fun P => P (0 : Fin 1))

/-- `distinguish`, misreading 3: another norm than the `ℓ_2` norm, or more norms. In every valid
environment of the class the disutility is `√(∑_j (p_j - q_j)²)`. So for three projects it is `√2`
from `e_0` to `e_1` and `√(3/2)` from `e_0` to `(0, 1/2, 1/2)`. And there are valid environments
with two voters and three projects outside the class: one with the `ℓ_3` norm, which is strictly
convex, one with the `ℓ_1` norm, and one with the norm that Mathlib gives to `Fin m → ℝ`, which is
the maximum norm. Misread forms that make it false: `E.StrictlyConvex`, or `E.IsLp p` for some
`p > 1` (at the `ℓ_3` norm); no condition on the norm (at all three); Mathlib's norm of
`Fin m → ℝ` in place of the `ℓ_2` norm (in the first part and at the third environment). -/
def Stmt_euclideanOnly : Prop :=
  (∀ E : Environment, E.Valid → environmentClass E →
    ∀ p q : Division E.numProjects, E.disutility p q = Real.sqrt (sqDist p q)) ∧
    LoopGT.Witness family (fun E => E.IsLp 3 ∧ E.StrictlyConvex ∧ E.numVoters = 2 ∧
      E.numProjects = 3 ∧ ¬ environmentClass E) ∧
    LoopGT.Witness family (fun E => E.IsLp 1 ∧ E.numVoters = 2 ∧ E.numProjects = 3 ∧
      ¬ environmentClass E) ∧
    LoopGT.Witness family (fun E => (∀ v, E.norm v = ‖(v : Fin E.numProjects → ℝ)‖) ∧
      E.numVoters = 2 ∧ E.numProjects = 3 ∧ ¬ environmentClass E)

/-! ## The whole statement -/

/-- `distinguish`, misreading 1: "for some `n` and `m` there is no such mechanism" in place of "for
all". `stmt` holds if and only if for all `n ≥ 2` and `m ≥ 3` no function `A` from the `n`-tuples of
divisions to the divisions has the three properties, written out here without the Setup's
predicates:

* strategy-proof for the squared Euclidean distance; squaring changes no comparison of distances;
* unanimous;
* proportional: if each voter `i` gives everything to the project `c i`, then the project `j` gets
  the fraction of the voters with `c i = j`.

So `stmt` says that there is none for `(2, 4)`, `(3, 3)` and `(3, 4)`, and it is refuted exactly by
some `n ≥ 2` and `m ≥ 3` with one such function. Misread forms for which this equivalence has no
proof short of settling cases of the question: `Witness` for `Holds`, which holds by `(2, 3)` alone
and says nothing about the other sizes; "no family of mechanisms, one for each `n` and `m`", which
is the same; and any further hypothesis on `A` (misreading 2). -/
def Stmt_everyPair : Prop :=
  stmt ↔ ∀ n m : ℕ, 2 ≤ n → 3 ≤ m → ¬ ∃ A : (Fin n → Division m) → Division m,
    (∀ (P : Fin n → Division m) (i : Fin n) (r : Division m),
      sqDist (P i) (A P) ≤ sqDist (P i) (A (Function.update P i r))) ∧
    (∀ p : Division m, A (fun _ => p) = p) ∧
    ∀ (c : Fin n → Fin m) (j : Fin m), (A fun i => unitDivision (c i)).share j =
      ((Finset.univ.filter fun i => c i = j).card : ℝ) / (n : ℝ)

/-! ## The properties of a counterexample -/

/-- `distinguish`, misreading 2, stronger properties: Pareto efficiency in place of unanimity, or
weak group strategy-proofness in place of strategy-proofness. In the valid environment `box` some
counterexample has neither: the box median `B`. At `p = (1/4, 0, 3/4)` and `p' = (0, 1/4, 3/4)` it
selects `(1/4, 1/4, 1/2)`, at distance `1/4` from both reports. The division `(1/8, 1/8, 3/4)` is at
distance `1/8` from both, and it is the outcome if both report it. Misread forms that make it
false: `IsCounterexample` with `ParetoEfficient` for `Unanimous`, or with
`WeaklyGroupStrategyProof` for `StrategyProof`. -/
def Stmt_weakVersions : Prop :=
  box.Valid ∧ ∃ A : box.Mechanism,
    IsCounterexample box A ∧ ¬ box.ParetoEfficient A ∧ ¬ box.WeaklyGroupStrategyProof A

/-- `distinguish`, misreading 2, further properties: anonymity, neutrality or continuity added. In
the valid environment `box` some counterexample has none of them: the changed box median `B'`. At
`(p*, e_0)` it selects `(1/2, 1/2, 0)`.

* Not anonymous: at `(e_0, p*)` it selects `(1/2, 1/4, 1/4)`.
* Not neutral: with the projects `0` and `1` exchanged, the profile is `((1/4, 0, 3/4), e_1)`, where
  it selects `(1/4, 1/2, 1/4)`, and not `(1/2, 1/2, 0)` with the two exchanged.
* Not continuous: at `((0, 1/4 - t, 3/4 + t), e_0)`, for small `t > 0`, it selects
  `(1/2, 1/4 - t, 1/4 + t)`.

Misread forms that make it false: `IsCounterexample` with `Anonymous`, with neutrality or with
continuity as a fourth property. -/
def Stmt_anyFunction : Prop :=
  box.Valid ∧ ∃ A : box.Mechanism,
    IsCounterexample box A ∧ ¬ box.Anonymous A ∧ ¬ Neutral box A ∧ ¬ ContinuousInShares box A

/-- `distinguish`, misreading 5: proportionality that is too weak. With the `ℓ_2` norm, two voters
and three projects some mechanism is strategy-proof, unanimous and sign proportional and satisfies
single-minded positive share, and still it is no counterexample: the rotated median `R`. At
`(e_0, e_2)` it selects `(1/3, 1/3, 1/3)`, and proportionality asks for `(1/2, 0, 1/2)`.

Since it is unanimous, it also selects `e_j` at each profile `(e_j, e_j)`. So it has the property in
which "single-minded" means one project for all voters, `∃ j, ∀ i, P i = e_j`.

Misread forms that make it false: `IsCounterexample` with `SignProportional`, with
`SingleMindedPositiveShare`, or with proportionality at the profiles `(e_j, e_j)` only. -/
def Stmt_exactProportions : Prop :=
  ∃ A : (euclidean 2 3).Mechanism,
    (euclidean 2 3).StrategyProof A ∧ (euclidean 2 3).Unanimous A ∧
      (euclidean 2 3).SignProportional A ∧ (euclidean 2 3).SingleMindedPositiveShare A ∧
      ¬ IsCounterexample (euclidean 2 3) A

/-- `distinguish`, misreading 6: strategy-proofness with a wrong quantifier, inequality or ideal
division. With the `ℓ_2` norm, two voters and three projects:

* Only single-minded profiles. The mean `(p + p') / 2` is unanimous and proportional, and at a
  single-minded profile no voter gains by any report. Still it is no counterexample: with the ideal
  `(1/2, 1/2, 0)` and the other report `e_0` it selects `(3/4, 1/4, 0)`, and if the voter reports
  `e_1`, her ideal.
* Only unit divisions as reports. The first mixed report `F` is unanimous and proportional, and no
  voter gains by reporting a unit division. For if some report is no unit division, then a voter
  who reports a unit division instead gets the outcome that she had, or had her ideal; and if both
  are unit divisions, the mean moves away from hers. Still it is no counterexample: at `(e_0, e_1)`
  it selects `(1/2, 1/2, 0)`, and if voter `0` reports `(3/4, 1/4, 0)`, that.

And with one voter and three projects, her report is a counterexample.

Misread forms that make it false: `IsCounterexample` with strategy-proofness at single-minded
profiles only, or for some report `r` (first part); for unit divisions `r` only (second part); with
a strict inequality, with the inequality reversed, or with the distances measured from the report
`r`, at any of which the last mechanism fails (third part). -/
def Stmt_everyReport : Prop :=
  (∃ A : (euclidean 2 3).Mechanism,
    (euclidean 2 3).Unanimous A ∧ (euclidean 2 3).Proportional A ∧
      (∀ P, (euclidean 2 3).SingleMinded P → ∀ i r,
        (euclidean 2 3).disutility (P i) (A P) ≤
          (euclidean 2 3).disutility (P i) (A (Function.update P i r))) ∧
      ¬ IsCounterexample (euclidean 2 3) A) ∧
    (∃ A : (euclidean 2 3).Mechanism,
      (euclidean 2 3).Unanimous A ∧ (euclidean 2 3).Proportional A ∧
        (∀ (P : (euclidean 2 3).Profile) (i : Fin 2) (k : Fin 3),
          (euclidean 2 3).disutility (P i) (A P) ≤
            (euclidean 2 3).disutility (P i) (A (Function.update P i (unitDivision k)))) ∧
        ¬ IsCounterexample (euclidean 2 3) A) ∧
    IsCounterexample (euclidean 1 3) (fun P => P (0 : Fin 1))

/-- `distinguish`, misreading 7: unanimity left out, or required only at the profiles in which all
voters report the same unit division, where proportionality implies it. With the `ℓ_2` norm, one
voter and two projects, some mechanism is strategy-proof and proportional and selects `e_j` if she
reports `e_j`, and still it is no counterexample: `e_0` if she gives at least half to project `0`,
and `e_1` otherwise. She gets the nearer of the two. At `(1/3, 2/3)` it selects `e_1`. Misread forms
that make it false: `IsCounterexample` without `Unanimous`, or with unanimity at unit divisions
only. -/
def Stmt_everyDivision : Prop :=
  ∃ A : (euclidean 1 2).Mechanism,
    (euclidean 1 2).StrategyProof A ∧ (euclidean 1 2).Proportional A ∧
      (∀ j : Fin 2, A (fun _ => unitDivision j) = unitDivision j) ∧
      ¬ IsCounterexample (euclidean 1 2) A

/-- `distinguish`, misreading 8: proportionality at every profile, so that the mechanism is the mean
of the reports. With the `ℓ_2` norm, two voters and two projects some counterexample is not the mean
at some profile: the phantom median. At `(e_1, (1/2, 1/2))` it gives `1/2` to project `0`, and the
mean is `1/4`. Misread form that makes it false: `IsCounterexample` with the mean at every profile
in place of `Proportional`. -/
def Stmt_notTheMean : Prop :=
  ∃ A : (euclidean 2 2).Mechanism, IsCounterexample (euclidean 2 2) A ∧
    ∃ (P : (euclidean 2 2).Profile) (j : Fin 2), (A P).share j ≠ 1 / 2 * ∑ i, (P i).share j

/-! ## Known cases -/

/-- `known`, [BBGPSS26], Theorem 4.6, and [FPPV21], Proposition 3.2: with two projects the uniform
phantom mechanism is strategy-proof, Pareto efficient, hence unanimous, and proportional. Here for
two voters, the phantom median. So the bound `m ≥ 3` of the question cannot be lowered. -/
def Stmt_twoProjects : Prop :=
  (euclidean 2 2).Valid ∧ ∃ A : (euclidean 2 2).Mechanism, IsCounterexample (euclidean 2 2) A

/-- `known`, [BXL27], Corollaries 1 and 3: with the `ℓ_2` norm, at least two voters and at least
three projects, no counterexample is Pareto efficient, and none is weakly group strategy-proof. -/
def Stmt_strongerVersions : Prop :=
  ∀ n m : ℕ, 2 ≤ n → 3 ≤ m →
    (¬ ∃ A : (euclidean n m).Mechanism,
      IsCounterexample (euclidean n m) A ∧ (euclidean n m).ParetoEfficient A) ∧
    ¬ ∃ A : (euclidean n m).Mechanism,
      IsCounterexample (euclidean n m) A ∧ (euclidean n m).WeaklyGroupStrategyProof A

end LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousL2EverySize.Calibration
