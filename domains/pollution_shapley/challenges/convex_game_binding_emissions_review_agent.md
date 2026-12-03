# Challenge review: `pollution_shapley@convex_game_binding_emissions`

Run: `runs/20261203T014645Z-setup_reviewer-claude-code-4335` (Setup Reviewer,
unattended). I wrote `notes_question.md` in the run directory, saying what a
faithful statement must say, before I opened the Lean file. The JSON file
names no baseline, so there were no baseline notes to write.

Files reviewed:

*   `domains/pollution_shapley/challenges/convex_game_binding_emissions.json`
*   `lean/LoopGT/Domains/PollutionShapley/Challenges/ConvexGameBindingEmissions.lean`

Source read:

*   [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value
    allocation of pollution cost reduction*, JEDC 27 (2003) 381-398, from
    `notes/sources/pz2003.pdf` (read with pdftotext). I read Section 5 with
    the constraint `0 ≤ e_i ≤ ē_i`, Sections 5.1 to 5.6, Proposition 2 and
    its Appendix, and the list of references.
*   Crossref for DOI 10.1007/BF01753431: L. S. Shapley, *Cores of convex
    games*, International Journal of Game Theory 1, pp. 11-26, issued
    December 1971. The DOI resolves to Springer.

Checks run:

*   `lake build LoopGT.Domains.PollutionShapley.Challenges.ConvexGameBindingEmissions`:
    the build completed successfully.
*   `loopgt.core.challenges.load(...)`: the JSON file parses as kind
    `conjecture`, with no sides.
*   `ci.gate.lean_lint.findings` on the Lean file: none.
*   `python -m loopgt selftest pollution_shapley`: the checkers pass their
    fixtures. `python -m loopgt status`: ledger OK.
    `python -m loopgt freeze check`: frozen files OK. The SHA-256 of
    `Setup.lean` matches `sealed.lock`.

## The question and the statement

Q8 asks a yes-or-no question. Take every valid game in which
`InteriorEmissions` fails, and the cooperative game `Γ(S, t)` built on the
unique constant feedback Nash equilibrium. Is that game convex for costs,
`v(K ∪ M) + v(K ∩ M) ≤ v(K) + v(M)` for all `K` and `M`, for every
`S, t ≥ 0`? My notes asked for the following:

*   a conjecture `stmt`, with no sides;
*   a quantification over exactly the valid games with
    `¬ InteriorEmissions`;
*   the quantity `charFun` on the constant FNE, which must be the value of
    the constrained optimum and not the interior closed form;
*   `IsConvexGame` in the direction for costs;
*   `S ≥ 0` and `t ≥ 0`;
*   a guarantee that the condition is not empty.

The statement, unfolded:

*   `stmt := Witness family (¬ InteriorEmissions) ∧ Holds family
    (¬ InteriorEmissions) (fun G => (∃ eN, IsConstantFNE eN) ∧ ∀ eN,
    IsConstantFNE eN → ∀ S t, 0 ≤ S → 0 ≤ t → IsConvexGame eN S t)`.
    `Holds` (`Core.lean`, line 41) is `∀ G, Valid G → ¬ Interior G → P G`,
    which is the question's set of games. It is word for word the sealed
    calibration target `Stmt_convexGame`, with `InteriorEmissions` replaced
    by its negation. Right.
*   **Condition not empty.** The `Witness` conjunct holds: any valid game
    with some `ē_i = 0` violates `InteriorEmissions`, because
    `n π / (γ (ρ + δ)) > 0` under `Valid`. The docstring says so. So `Holds`
    is not vacuous, and a refutation must refute the `Holds` part. Right.
*   **The equilibrium.** The question says "the unique constant feedback
    Nash equilibrium". The statement asks for existence and then covers
    every `eN` with `IsConstantFNE eN`. The domain's proved lemma
    `isConstantFNE_iff` (`Lemmas/Value.lean`, line 97, no `sorry`) gives
    `IsConstantFNE eN ↔ eN = nashEmissions` for every valid game, the
    binding ones included, where `e_i^N = max 0 (ē_i - π/(γ(ρ+δ)))`. So
    the existence conjunct is already known, and the universal over `eN`
    says the same as "on the unique equilibrium". The conjunct does not let
    a solution prove `stmt` without proving convexity. Right.
*   **The quantity.** `charFun` (Setup, [PZ03], Section 3, Step 4) gives
    `v({i}) = nashCost` and `v(K) = coalitionValue K`. `coalitionValue K`
    is the infimum of the coalition's cost over admissible paths with
    `0 ≤ e_i(τ) ≤ ē_i`, with the outsiders at `eN`. When a bound binds this
    is the constrained value, not (12), as the question requires. The
    proved lemma `coalitionValue_eq` evaluates it at the clipped emissions
    `bestEmissions`. Right.
*   **The convexity.** `IsConvexGame eN S t` is `∀ K M, v(K ∪ M) + v(K ∩ M)
    ≤ v(K) + v(M)`. This is [PZ03], (18), "v(K) + v(M) ≥ v(K ∪ M) +
    v(K ∩ M), for all K ⊆ I, M ⊆ I", in the direction for costs that the
    remark after Proposition 2 names ("strongly subadditive"). Right.
*   **Subgames.** The statement asks for `0 ≤ S` and `0 ≤ t`, as the
    question does. Right.

Non-triviality. The condition admits valid games, as the `Witness` conjunct
shows. The quantity `v` is not constant: it depends on `S`, `K` and the
parameters. A positive answer needs submodularity for every binding game,
every `S, t ≥ 0` and every pair of coalitions. A negative answer needs one
binding game and one pair of coalitions that violate it strictly.

I ran a quick sanity check in `/tmp`, outside the repository. It used the
closed form of the clipped optimum, `e_i^K = max 0 (ē_i - |K| π/(γ(ρ+δ)))`,
with the outsiders at `e_j^N`, exact rationals, and about 4000 random
binding games with `n` from 2 to 5. It found no violation. So the
conjecture is not false by an easy example. The check is evidence only and
plays no part in the verdict.

Imports: `LoopGT.Domains.PollutionShapley.Setup` only, which imports
`LoopGT.Core` and Mathlib. `stmt` is defined in the challenge's own
namespace. The docstring cites `isConstantFNE_iff` but does not import it.
Right.

Docstring and citations. I checked these against the PDF:

*   The quote of Proposition 2 is word for word.
*   The Shapley-in-the-core remark is in Section 5.6, just before
    Proposition 2.
*   The grand coalition's emission is (7), `ē_i - n π/(γ(ρ+δ))`.
*   The constraint `0 ≤ e_i ≤ ē_i` is in Section 5.
*   The Appendix proof substitutes (12), so it covers only the interior
    case.
*   The Shapley (1972) record (IJGT 1, 11-26, DOI 10.1007/BF01753431)
    agrees with Crossref.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none (`kind: conjecture`, `stmt : Prop`) | none | none. [PZ03], Proposition 2, covers only the interior case and is the calibration target, not a baseline. `frontier.md` lists no published result for the binding case. | right |

## Required changes

none

## Suggestions

none

## Open choices

1.  The statement includes the conjunct `Witness family (¬
    InteriorEmissions)` (`AGENTS.md`, rule 2). It is true by an easy
    example, so `¬ stmt` amounts to refuting the `Holds` part. The
    docstring says this.
2.  The statement asks for the existence of a constant FNE
    (`∃ eN, IsConstantFNE eN`) and then quantifies over every such `eN`.
    It does not name `nashEmissions`, which lives in `Lemmas/` and cannot
    be imported. By the proved `isConstantFNE_iff` this is the same as "on
    the unique equilibrium", as the question says. The form mirrors the
    sealed `Stmt_convexGame`.
3.  The condition is exactly `¬ InteriorEmissions`, and the interior games
    are not included. The question restricts to the binding games, and the
    interior case is the calibration target.
4.  The subgames are those with `S ≥ 0` and `t ≥ 0`, as in the question and
    in `IsConstantFNE`.

## Doubts for a human

none

VERDICT: APPROVE
