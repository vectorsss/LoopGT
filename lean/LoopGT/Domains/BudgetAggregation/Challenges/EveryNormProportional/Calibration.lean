module

public import LoopGT.Domains.BudgetAggregation.Challenges.EveryNormProportional

/-!
# Calibration of the challenge `every_norm_proportional`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/budget_aggregation/challenges/every_norm_proportional/calibration.json` lists names one
`Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only.

The targets test the parts of `stmt`: `environmentClass` (`Stmt_witness`, `Stmt_range`,
`Stmt_everyNorm`), `IsCounterexample` (`Stmt_exactProportions`, `Stmt_paretoEfficiency`,
`Stmt_anyFunction`, `Stmt_singleDeviations`) and the whole (`Stmt_normNotSeminorm`,
`Stmt_oneEnvironment`, `Stmt_everyEnvironment`, and the known cases `Stmt_strictlyConvexNorms` and
`Stmt_taxicabThree`).

No target says whether a valid environment of `environmentClass` has a counterexample, except where
a source has proved that it has none. `IsCounterexample` is defined for every environment, so a
target that needs a counterexample takes it in another one: with two voters, with two projects, or
with the zero seminorm, which is not a norm.

Voters and projects are numbered from `0`, and `e_j` is `unitDivision j`.

## The mechanisms

* The *phantom median* with two voters and two projects: the share of project `0` is the median of
  the two reported ones and a constant `t`. A division is `(x, 1 - x)`, so it is between the two
  reports, hence Pareto efficient, and a voter cannot move the median closer to her own share. It is
  proportional exactly for `t = 1/2`, since at `(e_0, e_1)` the share of project `0` is `t`.
* The *uniform median* `g(x, y, z)` of three numbers: the median of `x`, `y`, `z`, `1/3` and `2/3`.
  On `0` and `1` it is their mean. With three voters and two projects, it gives the share of project
  `0` of a mechanism that is strategy-proof, Pareto efficient and proportional, for the same
  reasons.
* The *box median* `B` of two reports on three projects: `q_0` is the median of `p_0, p'_0, 1/2`,
  and `q_1` the median of `p_1, p'_1, 1/2`. It is a division: two of the three divisions `p`, `p'`
  and `(1/2, 1/2, 0)` have a share `0` of at least `q_0`, and two a share `1` of at least `q_1`, so
  one has both and `q_0 + q_1 ≤ 1`. For the norm `|v_0| + |v_1|` it is strategy-proof, coordinate by
  coordinate. It is Pareto efficient: `q_0` and `q_1` are between the reports, so the distances of
  `q` from the two reports sum to the distance of the reports, the least sum there is.
* The *uniform box median* `U` of three reports on three projects: `q_0` and `q_1` are the uniform
  medians of the reported shares `0` and `1`. It is a division: for `s > 0`, `q_0 ≥ s` needs at
  least `3 s` voters with a share `0` of at least `s`, and likewise for `q_1`; if `q_0 + q_1 > 1`,
  the two groups have more than three members together, so one voter is in both and reports shares
  that sum to more than `1`. For the norm `|v_0| + |v_1|` it is strategy-proof, coordinate by
  coordinate, and it is proportional and unanimous. It is not Pareto efficient, but no division is
  strictly better for every voter: some voter is hurt by any change of `q_0`, and some voter by any
  change of `q_1`, so a division that is better for both changes each share by more than the other.

## Sources

* [BXL27] X. Bai, G. Xu and W. Li, as cited in the challenge: Theorem 1, for
  `Stmt_strictlyConvexNorms`.
* [BGSS25] F. Brandt, M. Greger, E. Segal-Halevi and W. Suksompong, as cited in the challenge:
  Theorem 1, for `Stmt_taxicabThree`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.EveryNormProportional.Calibration

open LoopGT.BudgetAggregation

/-! ## The environments -/

/-- The environment with `n` voters, `m` projects and the `ℓ_1` norm: Mathlib's norm of
`PiLp 1 (fun _ : Fin m => ℝ)`, restricted to the differences of divisions. -/
abbrev taxicab (n m : ℕ) : Environment where
  numVoters := n
  numProjects := m
  norm := (normSeminorm ℝ (PiLp 1 fun _ : Fin m => ℝ)).comp
    ((WithLp.linearEquiv 1 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ (diffSpace m).subtype)

/-- The environment with `n` voters, three projects and the norm `|v_0| + |v_1|`. It is a norm on
the differences of divisions, since there `v_2 = -(v_0 + v_1)`. -/
abbrev skew (n : ℕ) : Environment where
  numVoters := n
  numProjects := 3
  norm := (normSeminorm ℝ ℝ).comp (LinearMap.proj (0 : Fin 3) ∘ₗ (diffSpace 3).subtype) +
    (normSeminorm ℝ ℝ).comp (LinearMap.proj (1 : Fin 3) ∘ₗ (diffSpace 3).subtype)

/-- Three voters, three projects and the zero seminorm, which is not a norm: every disutility is
`0`. So every mechanism is strategy-proof and Pareto efficient. It is not valid. -/
abbrev degenerate : Environment where
  numVoters := 3
  numProjects := 3
  norm := 0

/-! ## Properties that the question does not name -/

/-- The mechanism is weakly efficient: at no profile is a division strictly better for every
voter. -/
def WeaklyEfficient (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ P : E.Profile, ¬ ∃ q, ∀ i, E.disutility (P i) q < E.disutility (P i) (A P)

/-- The mechanism is range-respecting ([BGSS25], Definition 2): every share is between the least and
the greatest reported one. -/
def RangeRespecting (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ (P : E.Profile) (j : Fin E.numProjects),
    (∃ i, (P i).share j ≤ (A P).share j) ∧ ∃ i, (A P).share j ≤ (P i).share j

/-- The mechanism is neutral ([BGSS25], Definition 6): if the projects are permuted in all reports,
they are permuted in the outcome in the same way. -/
def Neutral (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ (σ : Equiv.Perm (Fin E.numProjects)) (P Q : E.Profile),
    (∀ i j, (Q i).share j = (P i).share (σ j)) → ∀ j, (A Q).share j = (A P).share (σ j)

/-- The mechanism is continuous ([BGSS25], Definition 7) as a function of the shares of all reports,
written out with `ε` and `δ`. -/
def ContinuousInShares (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ P : E.Profile, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ Q : E.Profile,
    (∀ i j, |(Q i).share j - (P i).share j| < δ) → ∀ j, |(A Q).share j - (A P).share j| < ε

/-! ## The environments of the question -/

/-- `witness`: the class that `stmt` quantifies over has a valid instance, the `ℓ_1` environment
with three voters and three projects, the smallest pair of the question. -/
def Stmt_witness : Prop :=
  family.valid (taxicab 3 3) ∧ environmentClass (taxicab 3 3)

/-- `distinguish`, misreading 1: wrong sizes. The `ℓ_1` environment is in the class exactly if
`n ≥ 3` and `m ≥ 3`. So `(3, 3)` and `(4, 5)` are in it, and `(2, 3)`, `(3, 2)` and `(1, 3)` are
not. And both bounds matter, since there are counterexamples in valid environments just below them:

* with two voters and three projects, for the norm `|v_0| + |v_1|`: the box median `B`;
* with three voters and two projects, for the `ℓ_1` norm: the uniform median.

Misread forms that make it false: `2 ≤ numVoters` (at `(2, 3)`), no bounds (at `(1, 3)` and
`(3, 2)`), or `n = m = 3` alone (at `(4, 5)`). -/
def Stmt_range : Prop :=
  (∀ n m : ℕ, environmentClass (taxicab n m) ↔ 3 ≤ n ∧ 3 ≤ m) ∧
    ((skew 2).Valid ∧ ∃ A : (skew 2).Mechanism, IsCounterexample (skew 2) A) ∧
    (taxicab 3 2).Valid ∧ ∃ A : (taxicab 3 2).Mechanism, IsCounterexample (taxicab 3 2) A

/-- `distinguish`, misreading 2: a class of norms that is too narrow. The environment with three
voters, three projects and the norm `|v_0| + |v_1|` is valid and in the class. Its norm is

* not strictly convex: `(1, 0, -1)`, `(0, 1, -1)` and their midpoint all have norm `1`;
* no `ℓ_p` norm, and not symmetric in the projects: `e_0` is at distance `2` from `e_1` and at
  distance `1` from `e_2`.

Misread forms that make it false: a class with `E.StrictlyConvex`, with `∃ p, E.IsLp p`, or with a
norm that is symmetric in the projects. -/
def Stmt_everyNorm : Prop :=
  (skew 3).Valid ∧ environmentClass (skew 3) ∧ ¬ (skew 3).StrictlyConvex ∧
    (∀ p : ℝ, ¬ (skew 3).IsLp p) ∧
    (skew 3).disutility (unitDivision 0) (unitDivision 1) = 2 ∧
    (skew 3).disutility (unitDivision 0) (unitDivision 2) = 1

/-- `distinguish`, misreading 4: seminorms in place of norms, by a statement about every
`Environment` that leaves out `Environment.Valid`.

* The environment with three voters, three projects and the zero seminorm has at least three of each
  and has a counterexample, the mean of the reports; but it is not valid.
* If `stmt` is false, some valid environment of the class has a counterexample: only a norm refutes
  `stmt`.

Misread form: with a bare `∀ E : Environment` in place of `Holds family`, the zero seminorm refutes
`stmt`, so the hypothesis `¬ stmt` of the second part is a theorem. A proof of that part would then
give a norm with a counterexample, which answers the question. -/
def Stmt_normNotSeminorm : Prop :=
  environmentClass degenerate ∧
    (∃ A : degenerate.Mechanism, IsCounterexample degenerate A) ∧
    ¬ family.valid degenerate ∧
    (¬ stmt → ∃ E : Environment, E.Valid ∧ environmentClass E ∧
      ∃ A : E.Mechanism, IsCounterexample E A)

/-! ## The whole statement -/

/-- `distinguish`, misreading 3: a counterexample that has to work in many environments. `stmt`
implies, for each valid environment of the class on its own, that it has no counterexample. So one
mechanism in any one of them refutes `stmt`.

Misread forms for which this implication has no proof at hand:

* "no mechanism is so for every norm" and "for some norm there is none" (`Witness` for `Holds`):
  both are theorems, by the strictly convex norms (`Stmt_strictlyConvexNorms`), so a proof of the
  implication would be a proof that the answer to the question is yes;
* "no family of mechanisms, one for each `n ≥ 3`, is so for all `n`": a counterexample for one `n`
  is not such a family. -/
def Stmt_oneEnvironment : Prop :=
  stmt → ∀ E : Environment, E.Valid → environmentClass E →
    ∀ A : E.Mechanism, ¬ IsCounterexample E A

/-- `N` is a norm on the vectors of `ℝ^m` whose coordinates sum to `0`, written out without
Mathlib's structures. What `N` is at other vectors does not matter. -/
def IsNormOnDifferences {m : ℕ} (N : (Fin m → ℝ) → ℝ) : Prop :=
  (∀ v w, ∑ j, v j = 0 → ∑ j, w j = 0 → N (v + w) ≤ N v + N w) ∧
    (∀ (a : ℝ) v, ∑ j, v j = 0 → N (a • v) = |a| * N v) ∧
    ∀ v, ∑ j, v j = 0 → N v = 0 → v = 0

/-- `distinguish`, misreadings 3 and 4 and the statement as a whole. `stmt` holds if and only if for
all `n ≥ 3` and `m ≥ 3` and every norm `N` no function `A` from the `n`-tuples of divisions to the
divisions has the three properties, all of it written out here without the predicates of the Setup
and the challenge:

* strategy-proof: no voter gets strictly closer to her report `P i` by another report `r`;
* Pareto efficient: no division is at least as good for every voter and better for one;
* proportional: if each voter `i` gives everything to the project `c i`, then the project `j` gets
  the fraction of the voters with `c i = j`.

So `stmt` settles every triple of `n`, `m` and `N`, and it is refuted exactly by one triple with one
such function. Misread forms for which this equivalence has no proof short of settling cases of the
question: any of the misreadings 1 to 8 in `stmt`, such as a seminorm in place of `N`, one
counterexample for many triples, or a further property of `A`. -/
def Stmt_everyEnvironment : Prop :=
  stmt ↔ ∀ n m : ℕ, 3 ≤ n → 3 ≤ m → ∀ N : (Fin m → ℝ) → ℝ, IsNormOnDifferences N →
    ¬ ∃ A : (Fin n → Division m) → Division m,
      (∀ (P : Fin n → Division m) (i : Fin n) (r : Division m),
        N ((P i).share - (A P).share) ≤ N ((P i).share - (A (Function.update P i r)).share)) ∧
      (∀ P : Fin n → Division m, ¬ ∃ q : Division m,
        (∀ i, N ((P i).share - q.share) ≤ N ((P i).share - (A P).share)) ∧
          ∃ i, N ((P i).share - q.share) < N ((P i).share - (A P).share)) ∧
      ∀ (c : Fin n → Fin m) (j : Fin m), (A fun i => unitDivision (c i)).share j =
        ((Finset.univ.filter fun i => c i = j).card : ℝ) / (n : ℝ)

/-! ## The properties of a counterexample -/

/-- `distinguish`, misreading 5: another fairness condition in place of proportionality. With two
voters, two projects and the `ℓ_1` norm:

* some mechanism is strategy-proof, Pareto efficient and sign proportional and satisfies
  single-minded positive share, and still it is no counterexample: the phantom median with
  `t = 1/3`, which gives `1/3` to project `0` at `(e_0, e_1)` and not `1/2`;
* some counterexample does not select the mean at every profile: the phantom median with `t = 1/2`.
  At `(e_1, (1/2, 1/2))` it gives `1/2` to project `0`, and the mean is `1/4`.

Misread forms that make it false: `IsCounterexample` with `SignProportional` or
`SingleMindedPositiveShare` (first part), or with the mean at every profile (second part). -/
def Stmt_exactProportions : Prop :=
  (∃ A : (taxicab 2 2).Mechanism,
    (taxicab 2 2).StrategyProof A ∧ (taxicab 2 2).ParetoEfficient A ∧
      (taxicab 2 2).SignProportional A ∧ (taxicab 2 2).SingleMindedPositiveShare A ∧
      ¬ IsCounterexample (taxicab 2 2) A) ∧
    ∃ A : (taxicab 2 2).Mechanism, IsCounterexample (taxicab 2 2) A ∧
      ∃ (P : (taxicab 2 2).Profile) (j : Fin 2),
        (A P).share j ≠ 1 / 2 * ∑ i, (P i).share j

/-- `distinguish`, misreading 6: another efficiency condition in place of Pareto efficiency.

* With three voters, three projects and the norm `|v_0| + |v_1|`, some mechanism is strategy-proof,
  proportional, unanimous and weakly efficient, and still it is no counterexample: the uniform box
  median `U`. At `((1/2, 0, 1/2), (0, 1/2, 1/2), e_2)` it selects `(1/3, 1/3, 1/3)`, at distances
  `1/2, 1/2, 2/3`, and `(1/4, 1/4, 1/2)` is at distances `1/2, 1/2, 1/2`.
* With the zero seminorm, where every division is Pareto efficient, some counterexample is neither
  unanimous nor range-respecting: the mean at single-minded profiles, and `e_0` at all others.

Misread forms that make it false: `IsCounterexample` with `Unanimous` or with weak efficiency (first
part), or with `Unanimous` or range-respect (second part). -/
def Stmt_paretoEfficiency : Prop :=
  (∃ A : (skew 3).Mechanism,
    (skew 3).StrategyProof A ∧ (skew 3).Proportional A ∧ (skew 3).Unanimous A ∧
      WeaklyEfficient (skew 3) A ∧ ¬ IsCounterexample (skew 3) A) ∧
    ∃ A : degenerate.Mechanism, IsCounterexample degenerate A ∧
      ¬ degenerate.Unanimous A ∧ ¬ RangeRespecting degenerate A

/-- `distinguish`, misreading 7: anonymity, neutrality or continuity added. With the zero seminorm
some counterexample has none of them: the mean at single-minded profiles, and at all others `e_0` if
voter `0` gives at least half to project `0`, and `e_1` otherwise.

* Not anonymous: with `h = (0, 1/2, 1/2)`, it selects `e_0` at `(e_0, h, h)` and `e_1` at
  `(h, e_0, h)`.
* Not neutral: at `(e_2, h, h)` it selects `e_1`, and still does with the projects `0` and `1`
  exchanged.
* Not continuous: at `(e_0, e_1, e_1)` it selects `(1/3, 2/3, 0)`, and `e_0` at
  `((1 - t, t, 0), e_1, e_1)` for small `t > 0`.

Misread forms that make it false: `IsCounterexample` with `Anonymous`, with neutrality or with
continuity as a fourth property. -/
def Stmt_anyFunction : Prop :=
  ∃ A : degenerate.Mechanism, IsCounterexample degenerate A ∧
    ¬ degenerate.Anonymous A ∧ ¬ Neutral degenerate A ∧ ¬ ContinuousInShares degenerate A

/-- `distinguish`, misreading 8: weak group strategy-proofness in place of strategy-proofness. In
every environment a mechanism is a counterexample if and only if no single voter gains by another
report, it is Pareto efficient and it is proportional.

No example is at hand, that is a counterexample that is not weakly group strategy-proof. With two
voters there is none, since Pareto efficiency rules out a joint gain; and one in a valid environment
with `n ≥ 3` and `m ≥ 3` would answer the question. So the target asks that the condition on the
reports of one voter suffices. With `WeaklyGroupStrategyProof` in `IsCounterexample`, a proof would
have to show that the three properties exclude joint gains. -/
def Stmt_singleDeviations : Prop :=
  ∀ (E : Environment) (A : E.Mechanism), IsCounterexample E A ↔
    (∀ (P : E.Profile) (i : Fin E.numVoters) (r : Division E.numProjects),
      E.disutility (P i) (A P) ≤ E.disutility (P i) (A (Function.update P i r))) ∧
    E.ParetoEfficient A ∧ E.Proportional A

/-! ## Known cases -/

/-- `known`, [BXL27], Theorem 1, for proportionality, which implies sign proportionality: with a
strictly convex norm, `m ≥ 3` and `n ≥ 3`, there is no counterexample. Some such environment is
valid. -/
def Stmt_strictlyConvexNorms : Prop :=
  LoopGT.Witness family (fun E => environmentClass E ∧ E.StrictlyConvex) ∧
    LoopGT.Holds family (fun E => environmentClass E ∧ E.StrictlyConvex)
      (fun E => ∀ A : E.Mechanism, ¬ IsCounterexample E A)

/-- `known`, [BGSS25], Theorem 1, in its smallest case: with the `ℓ_1` norm, three voters and three
projects, there is no counterexample. The proof there compares the outcomes at six profiles. -/
def Stmt_taxicabThree : Prop :=
  ∀ A : (taxicab 3 3).Mechanism, ¬ IsCounterexample (taxicab 3 3) A

end LoopGT.BudgetAggregation.Challenges.EveryNormProportional.Calibration
