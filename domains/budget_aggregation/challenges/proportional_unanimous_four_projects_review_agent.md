# Review of the challenge `budget_aggregation@proportional_unanimous_four_projects`

Run `20261211T202215Z-setup_reviewer-claude-code-acb0`. Reviewed: the JSON
file, the Lean file, `calibration.json` and `Calibration.lean`. I wrote notes
on what a faithful statement must say from the question before I opened any
file of the unit (`notes_question.md` in the run directory).

`stmt` asks Q32 as its owner states it. It is `partOne ∧ partTwo`. Each part
is a `Witness` of its class together with `Holds` over the same family and
the same condition (`AGENTS.md`, rule 2). The calibration proves the
witnesses (`witness`), so `¬ stmt` says what the docstring says: some even
`n ≥ 2` has a mechanism for `ℓ_2` and three projects, or some symmetric norm
on four projects and some `n ≥ 1` have none. The audited target `bothParts`
writes `stmt` out without the Setup's predicates or the challenge's
definitions. I checked its right side against the owner's definitions word
for word.

Both modules build: `lake build
LoopGT.Domains.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects`
and `lake build ...ProportionalUnanimousFourProjects.Calibration`.
`selftest budget_aggregation`, `status` and `freeze check` pass. The
challenge takes no certificate.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none | none | none | right: the question is yes or no, so the kind is `conjecture`, with no side and no baseline. "A proof of both statements; or a refutation of one of them" is a proof of `stmt` or of `¬ stmt` |

## Definitions and statements

| Definition or statement | Source | Verdict | Note |
|---|---|---|---|
| JSON file | Q32 | right | `conjecture`, nothing else |
| `partOneClass` | Q32, part 1: "the Euclidean norm, three projects and every even number `n ≥ 2`" | right | `IsLp 2` of the Setup, with a real exponent, so it is `√(∑ v_j²)`. `numProjects = 3`, not `≥ 3`. `Even numVoters ∧ 2 ≤ numVoters`. For given `n` it fixes the norm on `diffSpace 3` |
| `IsProportionalRule` | the owner's definitions; [BXL27], Definitions 2, 4 and 7 | right | the Setup's `StrategyProof` (every profile, voter and report, weak inequality, distance from the true ideal), `Unanimous`, `Proportional` (exact share `(1/n) ∑_i p_ij` at single-minded profiles, which is the owner's `|{i : p_i = e_k}| / n`). No anonymity, as part 1 asks |
| `partOne` | Q32, part 1 | right | `Witness ∧ Holds … (∀ A, ¬ IsProportionalRule E A)`: for every environment of the class, no mechanism at all. The mechanism is a function on the profiles of `E`, so it is any function, not assumed continuous, anonymous or neutral |
| `ProjectSymmetric` | the owner's "symmetric norm"; `ProjectSymmetric` of `unanimity_restores_possibility` | right | identical, character for character, to the claim's definition (`Claims/UnanimityRestoresPossibility.lean:38`). Every permutation `σ` of the projects, `w_j = v_{σ(j)}`, `‖w‖ = ‖v‖` |
| `partTwoClass` | Q32, part 2: "four projects, every symmetric norm and every number `n ≥ 1`" | right | `numProjects = 4 ∧ ProjectSymmetric E`. `n ≥ 1` comes from `Environment.Valid.numVoters_pos`, and the norm is definite by `Valid.norm_definite` |
| `IsAnonymousProportionalRule` | the owner's definitions; [BXL27], footnote 2 | right | `IsProportionalRule ∧ Anonymous`. The Setup's `Anonymous` is footnote 2 of [BXL27] (`A(p_{σ(1)}, …, p_{σ(n)}) = A(P)`), which I read |
| `partTwo` | Q32, part 2 | right | `Witness ∧ Holds … (∃ A, …)`: the mechanism is chosen in each environment, after `n` and the norm, as "it may depend on `n`, on `m` and on the norm" allows |
| `stmt` | Q32, "Are both of the following statements true?" | right | a conjunction |
| nontriviality | | right | both classes have valid members (`witness`, `nonVacuous`). Part 2's property is met with one voter (`oneVoter`) and with `ℓ_1` (`taxicabFourProjects`), so it excludes no mechanism by its form. Part 1 is not refuted by its form either: `ℓ_2` with two voters and two projects has a mechanism with the three properties (`exactProportions`, third conjunct) |
| imports | | right | the Setup alone. `Calibration.lean` imports the challenge alone |
| docstring, [BXL27] | Section 2, Definitions 2, 4 and 7, footnote 2, Corollaries 1 and 3 | right | Corollary 1 is for `ℓ_p`, `1 < p < ∞`, with Pareto efficiency and "(or proportionality)"; Corollary 3 is for every strictly convex norm with weak group strategy-proofness, unanimity and "(or proportionality)". Both for `m ≥ 3`, `n ≥ 2`, as the docstring says. (The owner's reference attributes "every strictly convex norm" to Corollary 1, which is Theorem 1's scope; the challenge cites it correctly) |
| docstring, [FPPV21] | arXiv:1905.00457v2, Theorem 4.4, Sections 4, 5.3, 6 and 7 | right | moving phantom mechanisms are anonymous (before Theorem 4.4) and incentive compatible (Theorem 4.4); Section 6 constructs proportional and range-respecting ones; range respecting gives unanimity at once, the Modeler's inference, and correct. The quotation from Section 7 agrees with the text |
| docstring, the repository's claims | | right | it states what they settle, and imports neither |

## Calibration

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `witness` | witness | `ℓ_2(2,3)` is valid and in `partOneClass`; `ℓ_∞(1,4)` is valid and in `partTwoClass` | right |
| `partOneRange` | distinguish, misreading 3 | among `ℓ_2` environments, `partOneClass` is exactly `Even n ∧ 2 ≤ n ∧ m = 3`; `ℓ_2(4,3)` is valid | right: fails for "every `n ≥ 2`" at `(3,3)`, for "even without `2 ≤ n`" at `(0,3)`, for `m ≥ 3` at `(2,4)` |
| `symmetricNorm` | distinguish, misreading 4 | `ℓ_∞(1,4)` is in the class and is neither `ℓ_p` for any real `p ≥ 1` nor strictly convex; for each `k`, the weighted maximum norm with weight `2` at `k` is valid, invariant under every permutation fixing `k`, and not in the class | right: rules out `‖-v‖ = ‖v‖` or no condition, `∃ p ≥ 1, IsLp p`, strict convexity, one fixed transposition (take `k` outside it) and the stabiliser of one project. I checked the invariance by hand: `max_j c_j |v_{σ j}| = max_i c_{σ⁻¹ i} |v_i|` and `c ∘ σ⁻¹ = c` when `σ k = k` |
| `partTwoRange` | distinguish, Modeler's | `partTwoClass` of `ℓ_∞(n,m)` and of `ℓ_2(n,m)` holds exactly when `m = 4` | right |
| `nonVacuous` | distinguish, misreading 8 | in every valid environment of `partOneClass` the disutility is `√(∑ (p_j - q_j)²)`; in `ℓ_2(2,3)` it is `√2` from `e_0` to `e_1`; `ℓ_2(2,4)` is valid and in `partTwoClass` | right: with `witness`, an exponent `1/2` in `ℕ` or an unsatisfiable symmetry makes it false |
| `exactProportions` | distinguish, misreading 5 | in `ℓ_∞(2,4)` part 2's property forces `q_0 = 1/2`, `q_2 = 0` at `(e_0, e_1)`; the rotated median on `ℓ_2(2,3)` is SP, unanimous, anonymous and sign proportional and not `IsProportionalRule`; the phantom median on `ℓ_2(2,2)` has part 2's property and differs from the mean | right: sign proportionality fails the second conjunct; division in `ℕ` fails the third (no mechanism would have the property at `(e_0, e_1)`); the mean at every profile fails the third. The first conjunct's hypothesis can hold (below) |
| `anonymityPlace` | distinguish, misreading 6 | part 2's property implies `Anonymous`; the changed box median on `box` is SP, unanimous, proportional and not anonymous; `stmt` forbids every mechanism, anonymous or not, on `ℓ_2(2,3)` | right: the first conjunct rules out part 2 without anonymity, the second anonymity inside `IsProportionalRule`. Anonymity placed in `partOne` itself is the case discussed below |
| `oneVoter` | distinguish, Modeler's | with one voter, part 2's property is met (by the report of the voter) | right: rules out a property that no mechanism has, such as a strict inequality |
| `everyEvenNumber` | distinguish, misreading 1 | `stmt` forbids such a mechanism on `ℓ_2(4,3)` | right, with the remark below |
| `everySymmetricNorm` | distinguish, misreading 2 | `stmt` gives a mechanism with part 2's property on `ℓ_∞(3,4)` and on `ℓ_2(3,4)` | right: under the existential reading this has no proof short of settling those cases, and `ℓ_∞` is open by [FPPV21], Section 7 |
| `bothParts` | distinguish, misreading 7 | `stmt` is equivalent to both parts written out; in part 2 `A` is chosen after `n` and `N` | right: I checked the right side against the owner's definitions. `sqDist` in place of the norm changes no comparison. A disjunction fails `→`, the uniform reading `∀ n, ∃ A, ∀ N` fails `←`, dropping part 2 fails `→`; dropping part 1 is the case below |
| `strongerVersions` | known | for `ℓ_2`, `n ≥ 2`, `m ≥ 3`: no SP, unanimous, proportional mechanism is Pareto efficient or weakly group strategy-proof | right: [BXL27], Corollary 1 with `p = 2` (with unanimity as an extra hypothesis) and Corollary 3 (`ℓ_2` is strictly convex; SP is an extra hypothesis implied by WGSP). I read both statements |
| `taxicabFourProjects` | known | `ℓ_1(2,4)` is valid, `IsLp 1`, in `partTwoClass`, and has a mechanism with part 2's property | right: [FPPV21], Theorem 4.4 with Section 6's proportional, range-respecting phantom system; the mechanism is any of them for `n = 2` |

The audit proved all thirteen targets from the three standard axioms; I judged
what they say.

**Hypotheses.** Every hypothesis of a target can hold, and no target assumes
the answer on an instance other than its own. The targets with hypothesis
`stmt` (`everyEvenNumber`, `everySymmetricNorm`, `anonymityPlace`'s last
conjunct, `bothParts`) state what `stmt` implies, which is allowed. The
quantified hypotheses of `nonVacuous`, `anonymityPlace`, `oneVoter` and
`strongerVersions` are met by `witness`, `oneVoter` and small `ℓ_2`
environments. One needs an argument: the first conjunct of
`exactProportions` assumes a mechanism with part 2's property on
`ℓ_∞(2,4)`, a case [FPPV21] leaves open. Such a mechanism exists. The
repository's mechanism for `ℓ_2(2,4)` is a division for every profile, as
its claim proves, and is unanimous, anonymous and proportional, which do not
depend on the norm. It is the coordinatewise median with `0` in
`a = q_0+q_1-q_2-q_3` and the two other splits `b` and `c`. In these
coordinates a symmetric norm on `diffSpace 4` is absolute: changing the sign
of one coordinate is a permutation of the projects followed by `v ↦ -v`. So
the norm is monotone in `|a|, |b|, |c|` (Bauer, Stoer and Witzgall). Each
coordinate of the outcome is the nearest point to the voter's coordinate in
the interval of the two other values. So a misreport weakly increases every
`|ideal - outcome|` coordinate, and the mechanism is strategy-proof for
`ℓ_∞`. The conjunct therefore says something. It is also not needed for
misreading 5, which the second and third conjuncts rule out alone
(Suggestion 1).

**Misreadings of part 1 that no target can separate.** Part 1 follows from
the repository's refutation for `ℓ_2`, two voters and three projects. Given
`A` for `n = 2k`, `B(p, q) = A(p^k, q^k)` is strategy-proof by a chain of
`k` single deviations of voters with the same ideal, the argument of
[BXL27]'s proof of Theorem 1 for `f_S`. It is also unanimous and
proportional. So `partOne` is provable, and so are three misread forms of
it: misreading 1 (some even `n`), anonymity added inside `partOne`, and
part 1 dropped (misreading 7). Each of these is provably equivalent to
`stmt`. No `Prop` target about the challenge's definitions can tell
provably equivalent statements apart, and none of these readings would
change the answer to the question. `everyEvenNumber`'s docstring says this
honestly. I checked these three points by reading the Lean file instead.
`partOne` is `Holds` over all of `partOneClass`. Anonymity appears only in
`IsAnonymousProportionalRule`. `stmt` has both parts. So they are not
required changes.

**Records.** The three records of `proportional_unanimous_four_projects/sources.json`
are right. I read the texts in `notes/sources/`. [BXL27] (`bai2026.pdf`):
title, authors with full names, GEB 162 (2027) 104086, Definitions 2, 4 and
7, footnote 2, Theorem 1 and Corollaries 1 to 3. [FPPV21]
(`freeman_2021_truthful_aggregation.pdf`): arXiv:1905.00457v2 of 21 January
2022, Proposition 3.2, Theorem 4.4, Sections 5.3, 6 and 7. [BBGPSS26]
(`bei_2026_individual_fairness.pdf`): arXiv:2608.01228v1 of 2 August 2026,
Theorem 4.6. Both arXiv pages answer with the recorded titles, and both DOIs
redirect to Elsevier.

## Unverified sources

none

## Required changes

none

## Suggestions

1.  [calibration] In `Stmt_exactProportions`, take the first conjunct in
    `taxicab 2 4` (or state it for `Proportional` alone), where a target of
    the calibration proves that a mechanism with part 2's property exists.
    Then its hypothesis can visibly hold without the argument above.
2.  [wording] `Stmt_anonymityPlace`'s docstring says that the third conjunct
    under the misreading "has no proof short of the case `n = 2` of part 1".
    That case is proved by the repository's claim, so the conjunct does not
    rule out anonymity added to `partOne` itself. Say so, as
    `Stmt_everyEvenNumber`'s docstring does for misreading 1.
3.  A target could state the cloning reduction from `n = 2` to every even
    `n`. It would record in Lean that part 1 reduces to the repository's
    case, which a solver will need.

## Open choices

1.  A mechanism belongs to one environment, so it may depend on `n`, `m` and
    the norm. This is the owner's reading ("it may depend on `n`, on `m` and
    on the norm") and the Setup's.
2.  The Euclidean norm of part 1 is fixed by `IsLp 2` on the space of
    differences, not by naming one environment. For given `n` the two agree.
3.  "Every number `n ≥ 1`" of part 2 comes from `Environment.Valid`, not from
    `partTwoClass`. The effect is the same.
4.  The witnesses of the two parts are conjuncts of `stmt` (`AGENTS.md`,
    rule 2). They are proved, so they add no way to refute `stmt`.

## Doubts for a human

none

VERDICT: APPROVE
