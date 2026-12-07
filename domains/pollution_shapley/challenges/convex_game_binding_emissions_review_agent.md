# Review of the challenge `pollution_shapley@convex_game_binding_emissions`

Reviewer: Setup Reviewer, run `20261207T065740Z-setup_reviewer-claude-code-bf71`
(unattended). Unit: `convex_game_binding_emissions.json`,
`Challenges/ConvexGameBindingEmissions.lean`, and its calibration,
`convex_game_binding_emissions/calibration.json` and
`Challenges/ConvexGameBindingEmissions/Calibration.lean`. The Setup is sealed
and was not reviewed again.

Procedure. I wrote down what a faithful statement must say from the question
in `frontier.md` and the sealed Setup before opening the challenge's files
(`runs/<run>/notes_question.md`): for every valid game with
`¬ InteriorEmissions` (any `n ≥ 1`, no further restriction), at the constant
FNE of the Setup (`IsConstantFNE`), the Setup's `charFun` satisfies
`IsConvexGame` (cost direction, all pairs) for every `S ≥ 0`, `t ≥ 0`,
through `Holds`, with a `Witness` conjunct. The challenge is a conjecture, so
it has no sides and no baselines; step 2 had nothing to check. I recomputed
every value that the calibration's docstrings and the misreading list give
(`G₂`, `H₂`, `G₃`, and the closed-form values `1/2` and `1/4` of
misreadings 1 and 2) from `v(K) = Σ_{i∈K} (x_i - ē_i)²/2 + (|K|/2)(Σ_j x_j + S)`
with `x_i = max 0 (ē_i - |K|/2)` for members and `eN` for outsiders; all
agree.

Builds: `lake build LoopGT.Domains.PollutionShapley.Challenges.ConvexGameBindingEmissions`
and `lake build LoopGT.Domains.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration`
both complete successfully. `python -m loopgt selftest pollution_shapley`:
checkers pass their fixtures. The audit (task) proves all nine targets from
the three standard axioms.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none (`kind: conjecture`) | `stmt : Prop` | none: no published treatment of the binding case; the interior case is [PZ03], Proposition 2, the sealed target `Stmt_convexGame` | right: the JSON file has no `lower`/`upper`, as a conjecture requires |

## Definitions and statements

| Definition / statement | Source reference | Verdict | Note |
|---|---|---|---|
| `IsBinding G := ¬ G.InteriorEmissions` | question: "the valid games of the Setup in which `InteriorEmissions` fails" | right | Exactly the negation, `∃ i, ē_i < n π/(γ(ρ+δ))`; no hand rewriting, no restriction to asymmetric games or to `n = 3`. The "so that" clause of the question is a gloss and is rightly not a hypothesis. |
| `IsConvexAtEquilibrium G` | question: "built on the unique constant feedback Nash equilibrium ... `IsConvexGame` ... for every `S, t ≥ 0`"; [PZ03], (18) | right | `(∃ eN, IsConstantFNE) ∧ ∀ eN, IsConstantFNE → ∀ S t ≥ 0, IsConvexGame`. By `isConstantFNE_iff` / `exists_isConstantFNE` (`Lemmas/Value.lean`) the equilibrium exists and is unique for every valid game, so this is "on the unique equilibrium" and the existence conjunct is known, not a hidden way to refute. Uses the Setup's `charFun` (constrained infimum) and `IsConvexGame` (cost direction, all `K, M`). |
| `stmt := Witness family IsBinding ∧ Holds family IsBinding IsConvexAtEquilibrium` | question; `AGENTS.md`, rule 2 | right | Identical to the sealed `Stmt_convexGame` (`Statements.lean`) with `InteriorEmissions` replaced by its negation. Universal over games and over `S, t ≥ 0`; the `Witness` conjunct is true (target `witness`), so `¬ stmt` means a binding game that is not convex at its equilibrium in some subgame. Not trivial: the condition admits valid games, and convexity is a non-constant property (it fails for a non-equilibrium `eN`, see below). |
| Imports | `docs/domain_packs.md`, "Challenges" | right | The challenge imports only `LoopGT.Domains.PollutionShapley.Setup` (which imports Mathlib and the Core); the calibration imports only the challenge. |
| Module docstring | [PZ03], Sections 3, 5, 5.6, Proposition 2; Shapley (1971/72) | right as far as checked | Agrees with the domain's `findings.md` and `setup_review.md` (Proposition 2 in Section 5.6, its Appendix proof by substitution of (12)). The quotation of Proposition 2 and the place of the Shapley (1972) remark could not be checked against the text (see Unverified sources). |

## Calibration targets

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `witness` | `witness` | `symmetricGame` (`G₂`), `asymmetricGame` (`H₂`), `threePlayerGame` (`G₃`) are valid and in `IsBinding`: the class `stmt` quantifies over is not empty | right |
| `constrainedValue` | `distinguish`, misreading 1 | `charFun eN {0,1} 0 0 = 9/16` at every FNE of `G₂`; the closed form (6) gives `1/2` | right. The challenge does not define its own `v`, so with misreading 1 the closed form would have to enter `IsConvexAtEquilibrium`; `overlappingPairs` then ties that property to the Setup's `charFun`, whose binding value this target fixes. Hypothesis satisfiable (`G₂` valid, FNE exists). |
| `clippedEquilibrium` | `distinguish`, misreading 2 | every FNE of `H₂` has `eN 0 = 0` and `charFun eN {0} 0 0 = 9/32`; (11) gives `-1/4` and `1/4` | right. The unconstrained-`eN` variant is moreover false on `costDirection`: at `eN = (-1/4, -1/4)` in `G₂`, `v({0}) + v({1}) = 1/4 + 1/4 = 1/2 < 9/16 = v({0,1}) + v(∅)`, so `IsConvexAtEquilibrium G₂` would fail. |
| `symmetricBinding` | `distinguish`, misreading 3 | `G₂` is valid, in `IsBinding`, and its singletons have equal value `3/8` | right: false if the gloss or unequal bounds were a hypothesis of `IsBinding` |
| `bindingThreshold` | `distinguish`, misreading 4 | `IsBinding G₂` (kills "Nash bound binds"), `IsBinding H₂` (kills "every bound binds"), `¬ IsBinding G(1,1)` (kills the weak inequality) | right: each wrong rewrite fails one conjunct |
| `twoPlayers` | `distinguish`, misreading 5 | `H₂` has two players, is valid, in `IsBinding`, and `stmt → IsConvexAtEquilibrium H₂` | right: false if `IsBinding` restricted `n`; unprovable by unfolding if the restriction sat elsewhere in `stmt` |
| `overlappingPairs` | `distinguish`, misreading 6 | `IsConvexAtEquilibrium G` gives the inequality of (18) for every pair, overlapping ones included, at every FNE and `S, t ≥ 0` | right, with the limit noted under Suggestions: under the misreading it is not false on a known instance but would need "subadditive at the FNE ⇒ convex", which nobody has. No calibration can do better without a known non-convex game. |
| `costDirection` | `distinguish`, misreading 7 | `IsConvexAtEquilibrium G₂`, and strictly `v({0,1}) + v(∅) = 9/16 < 3/4 = v({0}) + v({1})` | right: the payoff direction makes the first conjunct false |
| `everyGame` | `distinguish`, misreading 8 | `stmt` gives `IsConvexAtEquilibrium` for every valid binding game | right: under the `Witness`/`∃ G` reading the implication is the open question itself. The `∃ (S, t)` variant is not separated, but it cannot change the answer (`v(K,S,t)` is `c(K) + |K| π S/(ρ+δ)`, independent of `t`, and `|K ∪ M| + |K ∩ M| = |K| + |M|`), as the misreading list notes. |

Hypotheses. Every target's hypotheses can hold: `IsConstantFNE` has a
solution on each named game (valid, `exists_isConstantFNE`);
`IsConvexAtEquilibrium` holds on `G₂` (`costDirection`); `stmt` appears only
as the antecedent of `stmt → …`, which the role allows. No target assumes the
answer on instances other than its own.

## Required changes

none

## Suggestions

1.  The docstring of `Calibration.lean` says "Targets 3, 4 and 7 are false
    under their misreading"; target 5 (`twoPlayers`) is also false when the
    restriction to `n = 3` is put into `IsBinding`, since it asserts
    `IsBinding asymmetricGame`. Saying so would make the summary exact.
2.  Add `challenges/convex_game_binding_emissions/sources.json` with the
    records of [PZ03] and Shapley (1971/72), which the challenge's docstring
    cites (`docs/source_records.md`, "Where"). Not part of the unit;
    `challenge-sources` can write it after the seal.

## Open choices

1.  The conjunct `Witness family IsBinding` (`AGENTS.md`, rule 2): true by
    `witness`, so `¬ stmt` amounts to refuting the `Holds` part. The
    docstring says so.
2.  `∃ eN, IsConstantFNE` then `∀ eN, IsConstantFNE → …` rather than naming
    the equilibrium: `nashEmissions` is in `Lemmas/` and cannot be imported;
    by `isConstantFNE_iff` the forms coincide. Mirrors `Stmt_convexGame`.
3.  The interior games are excluded: the question restricts to the binding
    ones; the interior case is the sealed target `convexGame`.
4.  Subgames with `S ≥ 0` and `t ≥ 0`, as in the question and in
    `IsConstantFNE`.
5.  One-player binding games (`n = 1`, `ē_0 < π/(γ(ρ+δ))`) are in the
    family; they are convex trivially. The question's "valid games of the
    Setup" includes them.

## Doubts for a human

none

## Unverified sources

*   L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation
    of pollution cost reduction*, Journal of Economic Dynamics and Control
    27(3) (2003) 381-398, DOI 10.1016/S0165-1889(01)00053-7: no copy in this
    work tree; I relied on the sealed Setup, the domain's record (read in
    full by the Modeler) and `findings.md` / `setup_review.md`. Unchecked:
    the quotation of Proposition 2 in the challenge's docstring, and whether
    the remark citing Shapley (1972) stands before or after Proposition 2 in
    Section 5.6 (the docstring says before, the question says Section 5.6
    "concludes from Proposition 2").
*   L. S. Shapley, *Cores of convex games*, International Journal of Game
    Theory 1 (1971/72) 11-26, DOI 10.1007/BF01753431: not read; cited only
    for the consequence (Shapley value in the core), which is not part of
    `stmt`.

VERDICT: APPROVE
