# Challenge review: `affine_congestion@paving_matroid_symmetric`

Run: `runs/20261202T150545Z-setup_reviewer-claude-code-e4f7` (Setup Reviewer,
unattended). Notes written before the Lean file was opened:
`notes_question.md` in the run directory. It covers what a faithful statement
must say and the baselines taken from the cited source.

Files reviewed:

*   `domains/affine_congestion/challenges/paving_matroid_symmetric.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/PavingMatroidSymmetric.lean`

Source read:

*   B. Hao and C. Michini, *Price of Anarchy in Paving Matroid Congestion
    Games*, the manuscript submitted to ACM TEAC,
    https://optimization-online.org/wp-content/uploads/2023/11/TEAC_Matroid.pdf
    (downloaded, read with pdftotext). I read Sections 1, 2 and 4 in full. In
    Section 5 I read the statement of Theorem 5.1, the outline of the
    reduction and Remark 2. From Section 6 I read the conclusion and the list
    of references ([12], [13]). I did not read the proofs of Sections 3 and 5.
*   Crossref for DOI 10.1145/3787968 gives the title, the authors Hao and
    Michini, *ACM Transactions on Economics and Computation* 14(3),
    pp. 1-25, 2026. The DOI resolves to dl.acm.org, which refused the fetch
    (HTTP 403). So I checked the theorem numbers against the manuscript only,
    and both files say that they use the manuscript's numbering.
*   Crossref for DOI 10.1007/978-3-031-71033-9_20 gives the same title,
    Lecture Notes in Computer Science, *Algorithmic Game Theory*, pp. 353-370,
    2024. The DOI resolves to link.springer.com. Crossref does not give the
    volume number 15156, and I did not confirm it elsewhere.

Checks run:

*   `lake build LoopGT.Domains.AffineCongestion.Challenges.PavingMatroidSymmetric`:
    the build completed successfully.
*   `loopgt.core.challenges.load(...)`: the JSON file parses. Kind `bound`,
    both sides `Rat`, `RaisesLowerBoundInLimit` on the lower side and
    `LowersUpperBound` on the upper side, no certificate.
*   `ci.gate.lean_lint.findings` on the Lean file: none.
*   `python -m loopgt selftest affine_congestion`: the checkers pass their
    fixtures. `python -m loopgt status`: ledger OK.
    `python -m loopgt freeze check`: frozen files OK.
*   `scripts/check_hm_lower.py` in the run directory builds the instance of
    [HM], Section 4, by brute force. Its 282 bases satisfy the basis-exchange
    axiom. The equilibrium profile of [HM] is a pure Nash equilibrium against
    every basis deviation of every player, and it costs 26. The optimum
    profile of [HM] costs 18. In my notes I also show that 18 is the optimum:
    there are 18 slots, `r_1` is used at most once per player, and every slot
    beyond 12 on the linear resources costs at least 3.

## The question and the statement

Q6 asks for the worst-case pure price of anarchy of the sum social cost of
symmetric congestion games with affine latencies in which every player's
strategies are the bases of a paving matroid on the facilities. My notes asked
for the following:

*   affine latencies `a_e x + b_e` with `a_e, b_e ≥ 0` and `N ≥ 1` players;
*   a common strategy set equal to exactly the bases of one matroid;
*   paving meaning `r(M) ≤ |C|` for every circuit `C`;
*   pure Nash equilibria with weak inequalities;
*   the ratio of an equilibrium's cost to the optimum;
*   a lower side that a sequence of instances or a single instance can meet,
    and an upper side over all instances of the class.

Definitions, unfolded:

*   `IsPaving M := ∀ C, M.IsCircuit C → M.eRank ≤ C.encard`. In Mathlib,
    `IsCircuit` is a minimal dependent subset of the ground set, and `eRank`
    is the common `ℕ∞` size of the bases. [HM], Section 2, says: "every
    circuit of M has cardinality r(M) or r(M) + 1". A circuit minus one
    element is independent, so `|C| ≤ r(M) + 1` always holds, and the two
    forms are equivalent. The form is also the question's. Right.
*   `IsPavingMatroidGame G := ∃ M : Matroid (Fin G.numFacilities), IsPaving M ∧
    ∀ i T, T ∈ G.strategies i ↔ M.IsBase ↑T`. Every player's strategy set is
    exactly the set of bases of one paving matroid, so the game is symmetric.
    This is [HM], Section 2: the matroid congestion game "where the strategy
    set of each player i is the set of bases B_i of a given matroid
    M_i = (R_i ⊆ R, I_i)", paving if every `M_i` is paving, and symmetric if
    `X_i = X_j`. The ground set of `M` may be a proper subset of the
    facilities, as `R_i ⊆ R` allows. On the finite type
    `Fin G.numFacilities` every base is finite, so the `Finset` coercion
    loses no base. Right.
*   The class is not empty. The instance of [HM], Section 4, is valid
    (`a_e, b_e ≥ 0`, six players, and a matroid always has a base) and
    belongs to the class. My script checks this up to the Lean encoding. So
    `upper` is not vacuous, and its docstring says so.
*   `sumExceeds G r := ∃ A, IsPureNash A ∧ ∃ P, IsProfile P ∧
    r * sumCost P < sumCost A` comes from the sealed Setup. For `r ≥ 0` it
    says that the game's PoA is above `r`. The worst case is therefore the
    supremum that the question asks for.
*   Monotonicity (`lean/LoopGT/Core.lean`): on valid games
    `sumCost P ≥ 0`, so `r' ≤ r` and `r * sumCost P < sumCost A` give
    `r' * sumCost P < sumCost A`. Hence `sumExceeds G b` gets weaker as `b`
    decreases. Right.
*   `lower c := RaisesLowerBoundInLimit family IsPavingMatroidGame sumExceeds
    (c : ℝ) (13/9)` unfolds to `13/9 < c` and, for every `b < c`, a valid
    game of the class whose PoA is above `b`, that is `PoA_paving ≥ c`. The
    limit form accepts a bound that a single instance attains exactly, as
    13/9 is, and a bound that a sequence of instances approaches. Right.
*   `upper c := LowersUpperBound family IsPavingMatroidGame sumExceeds
    (c : ℝ) (17/7)` unfolds to `c < 17/7` and, for every valid game of the
    class, every PNE `A` and every profile `P`, `sumCost A ≤ c * sumCost P`,
    that is `PoA_paving ≤ c`. Right.
*   Trivial solutions: the condition does not exclude every instance (see
    above), and the quantity is not constant. A game whose optimum costs 0
    has every PNE at cost 0: the facilities of an optimal profile have
    `a_e = b_e = 0`, so each player can deviate to its own optimal strategy
    at cost 0. Such a game never exceeds an `r ≥ 0`, so it cannot help a
    solution of either side. A rank-0 matroid, whose only strategy is `∅`, is
    in the class with every cost 0 and is equally harmless.
*   Imports: only `LoopGT.Domains.AffineCongestion.Setup`. Mathlib's
    `Matroid` comes in through it, and the module builds.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| lower (`RaisesLowerBoundInLimit`, `Rat`) | `lowerBaseline = 13/9` | [HM], Theorem 1.1, proved in Section 4: worst-case PoA of symmetric paving matroid congestion games with affine delays `≥ 13/9`, by one instance with N = 6, 13 resources and a rank-3 paving matroid; PNE cost 26, SO cost 18. The hypotheses are the class of the question. | right; I re-checked the instance by brute force |
| upper (`LowersUpperBound`, `Rat`) | `upperBaseline = 17/7` | [HM], Theorem 1.3, proved in Section 5: the PoA of symmetric paving matroid congestion games with affine delays is `≤ 17/7`, for every N. The hypotheses are the class of the question. | right |

## Definitions and statements

| Definition or statement | Source reference | Verdict | Note |
|---|---|---|---|
| `IsPaving` | [HM], Section 2, definition of paving matroid | right | equivalent to "r(M) or r(M)+1"; it is the question's form |
| `IsPavingMatroidGame` | [HM], Section 2, matroid congestion game, paving and symmetric | right | ground set may be a proper subset of the facilities, as `R_i ⊆ R` allows |
| `lowerBaseline` | [HM], Theorem 1.1, Section 4 | right | attained by one instance; the docstring describes it correctly |
| `upperBaseline` | [HM], Theorem 1.3, Section 5 | right | |
| `lower` | the question; Core `RaisesLowerBoundInLimit` | right | states `PoA_paving ≥ c > 13/9` |
| `upper` | the question; Core `LowersUpperBound` | right | states `PoA_paving ≤ c < 17/7`; the class is not empty |
| module docstring | [HM], Sections 1, 2, 4, 5, 6 | right | the quotes match the manuscript; "≈ 1.35" is from [HM] ref. [12], de Jong, Kern, Steenhuisen and Uetz (WAOA 2017, published 2018); Remark 2 and Section 6 do conjecture that 17/7 is not tight |
| JSON `lower.baseline` | [HM], Theorem 1.1 | right | value, N = 6, costs 26 and 18, the DOIs and pages match Crossref |
| JSON `upper.baseline` | [HM], Theorem 1.3 | right | |

## Required changes

none

## Suggestions

none

## Open choices

*   The ground set of the matroid may leave out facilities. [HM] allows
    `R_i ⊆ R`. The Setup takes a matroid on `Fin G.numFacilities` with any
    ground set, and the facilities outside it are in no strategy.
*   Rank-0 matroids are in the class. [HM] does not exclude them, and their
    PoA would be `0/0`. The Setup's `sumExceeds` never counts such a game
    above any `r ≥ 0`, so this changes nothing.
*   The convention for an optimum of cost 0 is the sealed Setup's
    `sumExceeds`, which needs no division. Such games have every PNE at
    cost 0, so the convention is harmless.
*   The lower side uses the limit form, `RaisesLowerBoundInLimit`. A solution
    may show `PoA_paving ≥ c` with an instance that attains `c` or with a
    sequence of instances, and both are lower bounds on the supremum.
*   The number of players is free (`N ≥ 1`), as in Theorems 1.1 and 1.3.

## Doubts for a human

*   The journal text (DOI 10.1145/3787968) was not open to me (HTTP 403), so
    the theorem numbers 1.1 and 1.3 are checked against the manuscript only.
    Both files say that they use the manuscript's numbering. The volume
    number LNCS 15156 of the conference version was not confirmed online.

VERDICT: APPROVE
