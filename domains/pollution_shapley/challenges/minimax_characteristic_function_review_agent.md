# Challenge review: `pollution_shapley@minimax_characteristic_function`

Run: `runs/20261203T021209Z-setup_reviewer-claude-code-386e` (Setup
Reviewer, unattended). My notes are `notes.md` in the run directory. I read
the question and the JSON file first, then the source. The JSON file is of
kind `conjecture` and names no baseline, so there was no baseline to look
up. I opened the Lean file before I had written my notes down. That breaks
the order the role sets, so the notes say so. I checked each expectation in
them against [PZ03] itself, not against the file.

Files reviewed:

*   `domains/pollution_shapley/challenges/minimax_characteristic_function.json`
*   `lean/LoopGT/Domains/PollutionShapley/Challenges/MinimaxCharacteristicFunction.lean`

Sources read:

*   [PZ03] L. Petrosjan and G. Zaccour, JEDC 27 (2003) 381-398, from the
    owner's copy `notes/sources/pz2003.pdf`. I read Section 3 (Steps 2 to
    5), Section 4.2 in full, Proposition 2 with (18) and the Appendix.
    Section 4.2 says: "A first option is the one offered by Von Neumann and
    Morgenstern (1944) where they assumed that the left-out players
    maximize the cost of the considered coalition. This approach, which
    gives the minimum guaranteed cost, does not seem to be the best one in
    our context." The docstring quotes this verbatim. The Appendix proof
    starts "Using (12)", as the docstring says.
*   von Neumann and Morgenstern (1944) is not opened. The file cites it only
    as [PZ03] cites it, and says so.

Checks run:

*   `lake build LoopGT.Domains.PollutionShapley.Challenges.MinimaxCharacteristicFunction`:
    Build completed successfully.
*   `loopgt.core.challenges.load(...)` returned kind `conjecture` and no
    sides.
*   `ci.gate.lean_lint.findings` on the Lean file reported no findings.
*   `python -m loopgt selftest pollution_shapley`: the checkers pass their
    fixtures.
*   `python -m loopgt status` reported the ledger OK, and
    `python -m loopgt freeze check` reported the frozen files OK.
*   The SHA-256 of `Setup.lean` matches its entry in `sealed.lock`.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none (conjecture) | `stmt : Prop` | none: no published result answers the question for this model (frontier.md, Q11) | right: a yes-or-no question has no baseline |

## Definitions and statement

| Definition | Source reference | Verdict | Note |
|---|---|---|---|
| module docstring, the question | `questions.json` / `frontier.md`, Q11 | right | Restates the question word for word. It says that only the first part is stated and why. |
| `worstCost G K e S t` | [PZ03] 4.2: "the left-out players maximize the cost of the considered coalition" | right | `sSup` of `Game.coalitionCost K e'` (the cost of [PZ03], Step 3) over admissible `e'` that agree with `e` on `K`. The outsiders' paths are free in `[0, ē_j]` and measurable, the same `Game.Admissible` as the Setup. The set is nonempty (`e' = e`) and bounded above (the integrand is bounded times `e^{-ρ(τ-t)}`), so `sSup` is never the junk value. |
| `minimaxCharFun G K S t` | [PZ03] 4.2: "the minimum guaranteed cost" | right | `sInf` of `worstCost` over admissible `e`: inf over `e_K`, sup over `e_{I\K}`, the upper value, which is the guaranteed cost. The set is nonempty, since constant profiles are admissible when `ē_i ≥ 0`. It is bounded below by 0 for `S ≥ 0`. `v(∅) = 0` because `coalitionCost ∅ = 0`. For `K = I`, `e' = e` is forced, so `v(I) = coalitionValue univ`, which is [PZ03], Step 1. |
| singletons | von Neumann-Morgenstern definition, as [PZ03] 4.2 states it | right | The same formula holds for every coalition. The docstring says so and notes that [PZ03]'s `charFun` gives a singleton its Nash cost instead. The question replaces the whole characteristic function, so the uniform formula is the right reading. |
| `IsConvexMinimaxGame G S t` | [PZ03] Prop. 2, (18) | right | `v(K ∪ M) + v(K ∩ M) ≤ v(K) + v(M)` for all `K, M`. This is the inequality for costs, the same as the sealed `Game.IsConvexGame`. |
| `stmt` | Q11, first part: "Is the resulting cooperative game convex for costs" | right | `Witness family True ∧ Holds family True (∀ S t, 0 ≤ S → 0 ≤ t → IsConvexMinimaxGame G S t)`. It covers every valid game with no `InteriorEmissions` condition ("for the games of the Setup") and every subgame with `S, t ≥ 0`, as the sealed `Stmt_convexGame` does. The `Witness` conjunct is `Stmt_nonempty`, so it is true, and `¬ stmt` exactly means that some valid game fails (18) in some subgame. It is not trivial. The condition excludes no valid game, and the quantity depends on `K`, `S` and the game. |
| imports | `docs/domain_packs.md`, "Challenges" | right | `public import LoopGT.Domains.PollutionShapley.Setup` only. The Core comes through it. |
| docstring, "inf-sup should not matter" | own check (`notes.md`) | right | The cost of `K` depends on the outsiders only through `kπ/(ρ+δ) ∫ e^{-ρ(τ-t)} Σ_{j∉K} e_j`, which increases in each `e_j`. So `ē_j` is dominant, and the docstring rightly calls this unproved in the repository. |
| docstring, "integrand nonnegative ... stock in `[0, S + Σ ē_j/δ]`" | own check | right for `S ≥ 0` | It holds for the subgames of `stmt`. For `S < 0` the stock can be negative (Suggestion 1). |
| docstring, sources | [PZ03] title page, 4.2, Appendix | right | The citation, DOI and quotes match the copy I read. |

## Required changes

none

## Suggestions

1.  [wording] In "The characteristic function", the sentence on the
    integrand says that it is nonnegative and that the stock stays in
    `[0, S + Σ_j ē_j / δ]`. Both need `S ≥ 0`, which `stmt` assumes, so the
    sentence could say "from `S ≥ 0`". Boundedness, which is what the
    sentence is there for, holds for every `S`.
2.  The answer to the stated part looks like yes, by a short argument. With
    `ē_j` dominant for the outsiders, `c = π/(ρ(ρ+δ))` and `k = |K|`, the
    value is
    `v(K) = k (πS/(ρ+δ) + c Σ_j ē_j) + Σ_{i∈K} h_i(k)`, where
    `h_i(k) = min_{a ∈ [0, ē_i]} (γ/(2ρ) a² - k c a)`. Each `h_i` is concave
    and nonincreasing in `k`, so `v` is submodular (`notes.md`). The
    Modeler's random check found no violation either. This does not affect
    faithfulness: the Lean proof is still real work. But the owner may want
    the second part of Q11, the comparison of the Shapley value and the
    IDP, registered as a question of its own, with Lean counterparts of
    `Game.shapley` and `Game.idp` on `minimaxCharFun`. That is where the
    open content of Q11 lies. This is outside the unit.

## Open choices

1.  The information structure of the outsiders. [PZ03] does not fix it for
    the von Neumann-Morgenstern option. The challenge uses open-loop
    admissible paths, with the outsiders knowing the whole path of `K`.
    Because `ē_j` is dominant, this gives the same value as feedback or
    non-anticipative outsiders. The docstring says so.
2.  The order inf-sup, the upper value. [PZ03] names "the minimum guaranteed
    cost", so this order is right. By the same dominance it equals
    sup-inf, and so the value of the zero-sum game between `K` and `I \ K`
    that von Neumann and Morgenstern use.
3.  Singletons use the same formula, not their Nash cost. This follows the
    question, which replaces the characteristic function as a whole.
4.  Every valid game, with no interior condition, and every subgame with
    `S ≥ 0` and `t ≥ 0`. This matches "for the games of the Setup" and the
    sealed `Stmt_convexGame`.
5.  The second part of Q11 (the Shapley value and the IDP) is not stated.
    It asks for a description, not a proposition. The docstring says so
    under "What is left out".

## Doubts for a human

none

VERDICT: APPROVE
