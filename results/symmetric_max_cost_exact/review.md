# Review: symmetric_max_cost_exact

Reviewer run `20261202T160944Z-reviewer-claude-code-00ed`, first round.
Unit: `domains/affine_congestion/claims/symmetric_max_cost_exact.json` and
`lean/LoopGT/Domains/AffineCongestion/Claims/SymmetricMaxCostExact.lean`
(commit `e9f8ab8`). My literature search is in `review_literature.md`,
written before I read the evidence, the proof, the refutation report and
`frontier.md`.

## The claim

For symmetric atomic unweighted congestion games with affine latencies
`a_e k + b_e` (`a_e, b_e >= 0`) and exactly `N` players, the pure price of
anarchy of the maximum social cost is `(5N + 1)/(2N + 2)` for `N >= 3`,
`5/3` for `N = 2` and `1` for `N = 1`. The upper bound
`(5n + 1)/(2n + 2)` holds for every valid symmetric game with `n` players.

## Soundness

### Verification

*   `python -m loopgt audit affine_congestion` (run by me, full domain):
    `LoopGT.AffineCongestion.SymmetricMaxCostExact.symmetricMaxCostExact`
    is `proved`, axioms `propext`, `Classical.choice`, `Quot.sound`, no
    literature axioms, no vacuity flag. All nine calibration targets are
    also `proved`. Review levels: Setup `human`, the claim `draft`.
*   No certificates (`certificates: []`), so `loopgt verify` has nothing to
    check.
*   The commit `e9f8ab8` touches only the claim unit, its folder
    `Claims/SymmetricMaxCostExact/` and `results/symmetric_max_cost_exact/`.
    `freeze check`: OK.
*   The Lean files contain no `sorry`, `axiom` or `native_decide`; the
    two-player and one-player games are checked by `decide` on natural-number
    costs.

### Faithfulness

The statement is about the sealed Setup (`Setup.lean`, listed in `FROZEN`
and in `sealed.lock`): `family`, `Game.Valid`, `Game.IsSymmetric`,
`maxExceeds`. It uses Core predicates:

*   `Witness family IsSymmetric ∧ LowersUpperBound family IsSymmetric
    symMaxExceeds 1 5`: `1 < 5`, and no valid symmetric game with `n`
    players has a pure Nash equilibrium `A` and a profile `P` with
    `Max(A) > (5n + 1)/(2n + 2) Max(P)`. `symMaxExceeds G r` is
    `maxExceeds G ((5n + r)/(2n + 2))` with `n = G.numPlayers`, the same form
    as the sealed challenge `max_cost_symmetric_n_players`, and `r = 5` is
    exactly `5/2`, CK05 Theorem 7. Monotone in `r`, as `maxExceeds` is
    monotone in its threshold on valid games.
*   For each `N >= 3`, `ExceedsInLimit family (SymWith N) maxExceeds
    ((5N + 1)/(2N + 2))`, discharged by the sealed calibration theorem
    `symmetricMaxLowerBound`.
*   `ExactValue 2 (5/3)` and `ExactValue 1 1`: each is a `Witness`, a
    `LowersUpperBound` with baseline `5/2` and an `ExceedsInLimit`, all over
    `SymWith N`. Every `LowersUpperBound` has its `Witness` beside it.

Together these say exactly that the supremum of `Max(A)/Max(P)` over valid
symmetric `N`-player games is the stated value (games with `Max(P) = 0`
exceed nothing, as the Setup documents). No assumption beyond the Setup's
`Valid` and symmetry is used, and `claim.md` names both in its first
paragraph.

### Honest labelling

*   Title, `claim.md`, `summary.md` and `result.json` claim the exact values
    for every `N`, which the theorem proves. Trust level L1 is right.
*   `claim.md` states that the values are *attained*. The Lean statement
    gives `ExceedsInLimit`, not attainment. I checked attainment myself
    (below) and it is true, and `claim.md` keeps the formal statement
    (items 1-4) separate from that sentence; I list it as a suggestion, not a
    required change.
*   The known results used are cited: CK05 Theorem 8 (lower bound,
    `N >= 3`), Theorem 3 (the summed inequality (II)), Theorem 7 (the
    baseline and the proof it refines). See Suggestion 2 on the origin of
    inequality (I).
*   The statement that the authors' remark is "false for `N = 1` and
    `N = 2`" is right: the remark after Theorem 6 of the authors' version is
    unqualified in `N`, and the claim proves the values `1 < 3/2` and
    `5/3 < 11/6`.

### The refutation report

The Explorer (`review_refutation.md`) found no counterexample
(`REFUTATION: none`). I checked every instance it gives, with my own script
(`runs/20261202T160944Z-reviewer-claude-code-00ed/check.py`, written
independently of the Explorer's and the Researcher's scripts):

*   `N = 2` game of `claim.md` (slopes `3, 1, 2, 1, 2`, strategies
    `{0,1,3}, {2,4}, {1,2}, {3,4}`): full enumeration of the 16 profiles.
    Optimum of `Max` is `3`; the worst pure Nash equilibrium has `Max = 5`;
    ratio exactly `5/3`. Confirmed, and it agrees with `Examples.lean`.
*   `N = 1` game: trivially ratio `1`. Confirmed.
*   `N = 1..5`: an LP over facility types (nonempty subsets of the `2N`
    labels `A_1..A_N, P_1..P_N`), maximising `c_1(A)` subject to every Nash
    inequality and `c_j(P) <= 1`, whose value is the supremum of
    `Max(A)/Max(P)` over symmetric `N`-player games. Values `1, 5/3, 2,
    21/10, 13/6` (HiGHS), equal to the claimed values; the rationalised
    primal optimum of each is an explicit game, checked in exact arithmetic
    to be a pure Nash equilibrium with ratio exactly the claimed value. So
    the values are attained for `N <= 5`, and nothing above them exists for
    `N <= 5`. This matches the Explorer's table for `N = 1..5`; I did not
    rerun `N = 6, 7`.
*   I also checked the two identities of `claim.md` at `y = 1`
    (`-N(x-1)(x-2)` and `-N(x-2)^2 - 1`) by hand: right.

Nothing in the report or in my checks contradicts the claim. The upper bound
for every `N` rests on the Lean proof, which the audit checks.

Soundness holds: verified (L1), faithful, honestly labelled.

## Source records

Both records describe texts I read in full (see the table). The DOI
`10.1145/1060590.1060600` resolves to the ACM DL page of the STOC 2005 paper;
Crossref gives the title, the authors George Christodoulou and Elias
Koutsoupias, pages 67-73 and the year 2005. The second link,
`https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf`, is the 11-page
authors' version (byte-identical to the copy on Koutsoupias's Oxford page).

*   Record 1, `upper_bound`, Theorem 7, `5/2`, improved to
    `(5N+1)/(2N+2); 5/3 at N = 2; 1 at N = 1`: right; the theorem proves
    each, and each is below `5/2`.
*   Record 1, `lower_bound` and `construction`, Theorem 8,
    `(5N+1)/(2N+2)`: right (the construction needs `N >= 3`, which
    `claim.md` says).
*   Record 1, `poses_question`, Table 1, `answered: full`: Table 1 lists the
    symmetric MAX entry as `(5N+1)/(2N+2) ··· 5/2`; the claim gives the exact
    value at every `N`, so `full` is right.
*   Record 2, `upper_bound` Theorem 6 `5/2`: right (numbering of the
    authors' version). `lower_bound` Theorem 3, "for both the maximum and the
    average social cost", `(5N-2)/(2N+1)`, improved to `5/3 at N = 2`:
    right, `5/3 > 8/5`, proved by the `N = 2` game. `contains_result`,
    remark after Theorem 6: right, the remark asserts the value without
    proof.
*   Every source that `claim.md`, `evidence.md` and `summary.md` cite has a
    record (they cite only these two texts of CK05).

## Significance

*   **Baseline (my search).** Upper bound `5/2` for every `N` (CK05,
    Theorem 7). Lower bound `(5N+1)/(2N+2)` for `N >= 3` (Theorem 8), and
    `8/5` at `N = 2` (authors' version, Theorem 3). The value
    `(5N+1)/(2N+2)` is asserted without proof after Theorem 6 of the
    authors' version, and the proceedings' Table 1 leaves the range open. I
    found no full version, no thesis chapter and no follow-up (CKS 2011,
    van den Bosse-Uetz-Walter 2022, Kleer-Schäfer 2017 and others in
    `review_literature.md`) that proves it or treats the max cost of
    symmetric games.
*   **Novel?** Yes: the first proof of the upper bound for `N >= 3`, and new
    values at `N = 2` (`5/3`, which also raises the published lower bound
    `8/5`) and `N = 1`. It is not KNOWN: an announced value with no published
    proof, which is moreover false as stated at `N = 1, 2`, is not a result
    in the literature, and the argument is not a standard corollary.
*   **Meaningful?** It covers the whole class at every `N`, not a corner.
*   **Size of the gain.** Here it falls short. The value for `N >= 3` is the
    one the source's authors announced, so what is new there is the proof,
    not the number. The improvement over `5/2` is `2/(N + 1)`, which
    vanishes as `N` grows: the price of anarchy of the class over all `N`
    stays `5/2`, and every qualitative conclusion of CK05 stands. The proof
    keeps the overlap term of the per-player Nash inequality from the proof
    of CK05 Theorem 3 and adds the summed inequality of the same theorem,
    with LP-found multipliers: CK05's own two inequalities, reweighted. The
    `N = 2` value is a genuine correction, but of a small case.

Grade: INCREMENTAL. Criterion that fails: rubric B, "new but ... its gain is
small" (with 6, a known argument with new constants, close behind). The
baseline it fails against: the value `(5N + 1)/(2N + 2)` announced in the
authors' version of CK05 (remark after Theorem 6), and the argument of
CK05's Theorem 3 (per-player deviations to every `P_j` keeping the term
`-|P_j ∩ A_i|`, summed over players), reweighted.

Strongest reason for a higher grade that I considered: it settles an open
entry of Table 1 of a heavily cited STOC paper after twenty years, is fully
formalised, and shows that the announced formula fails for `N = 1, 2`. It
does not lift the grade because the formula for `N >= 3` was already
announced by the authors, the asymptotic value is unchanged, and the proof is
a short recombination of the source's inequalities; a referee would see a
good note, not a new result about the class. This is a judgement call, and I
record it as one.

Strongest reason to reject that I considered: that the result is already in
the literature, as the authors' version "contains" it. It fails: there is no
published proof that I could find, the proceedings list the case as open,
and the announced formula is wrong at `N = 1, 2`. A second candidate, a
faithfulness gap through `Max(P) = 0` or through the reliance on the
calibration proof `symmetricMaxLowerBound`, also fails: the Setup handles
`Max(P) = 0` explicitly, and the calibration theorem is sealed and audited
`proved`.

## Required changes

none

## Source checks

| Source | Read the text | Check |
|---|---|---|
| G. Christodoulou, E. Koutsoupias, *The Price of Anarchy of Finite Congestion Games*, STOC 2005, pp. 67-73, DOI 10.1145/1060590.1060600 | yes, the proceedings text (copy at math.uwaterloo.ca, also at math.cmu.edu), in full for the linear case; DOI and Crossref record opened | right |
| G. Christodoulou, E. Koutsoupias, *The price of anarchy of finite congestion games*, authors' version, 11 pp., https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf | yes, in full for the linear case; link opened | right |

## Suggestions

1.  `claim.md` says the values are attained. The Lean statement proves
    `ExceedsInLimit` only. Either add attainment to a later claim (for
    `N = 2` and `N = 1` it follows from `Examples.lean`; for `N >= 3` from
    the construction of CK05 Theorem 8) or say "every smaller value is
    exceeded; the values are attained (not part of the Lean statement)".
2.  Credit the per-player inequality (I), with its term
    `-sum_e a_e y_e z_e`, to the proof of CK05 Theorem 3, which writes
    `c_i(A) <= sum_{e in P_j} n_e(A) + |P_j| - |P_j ∩ A_i|` before summing
    over players. `summary.md` presents "keeps the facilities it already
    uses" as the new idea; the new step is to keep it per player and combine
    it with the summed form.
3.  The claim settles the sealed challenge `max_cost_symmetric_n_players`:
    its upper bound gives `upper 1`, and together with CK05 Theorem 8 it
    shows that `lower c` fails for every `c > 1`. `claim.md` does not
    mention the challenge; the operator may want a solution
    (`new-solution`) for it as well.
4.  CK05 Table 1 lists `(5N+1)/(2N+2)` as a lower bound for every `N`; the
    claim shows that it is not one at `N = 1, 2`. Saying so would make the
    correction to the source complete.
5.  For the owner, not the Researcher: the module docstring of the sealed
    `Setup.lean` still says "DRAFT until the review ... is complete". It
    does not affect the claim.

## Unverified sources

none

## Source records

none

SIGNIFICANCE: INCREMENTAL
VERDICT: APPROVE
