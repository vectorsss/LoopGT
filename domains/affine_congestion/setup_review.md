# Setup review: affine_congestion

The Setup is frozen only after a human has ticked every box. Lean guarantees
that a proof matches the Setup. Only this review guarantees that the Setup
matches the intended model.

Source: G. Christodoulou and E. Koutsoupias, *The price of anarchy of finite
congestion games*, Proceedings of the 37th Annual ACM Symposium on Theory of
Computing (STOC 2005), pages 67-73,
https://doi.org/10.1145/1060590.1060600, cited below as [CK05]. Read in full
from the proceedings version (six pages).

Scope. The Setup formalises the model of [CK05], Section 2, with the linear
latencies `f_e(k) = a_e k + b_e`, `a_e, b_e >= 0` (Sections 1.1 and 2), and
the pure Nash equilibria and both social costs of Section 3. Out of scope, and
not stated: the polynomial latencies of Section 4 (Theorems 9 to 13), the mixed
equilibria of Section 5 (Lemma 3, Theorem 14), and the remarks that the
constructions of Theorems 2 and 6 can be made network congestion games (the
Setup has no network structure).

## Degenerate instances

| Excluded instance | Source passage | Field of `Valid` | Status |
|---|---|---|---|
| no players (`numPlayers = 0`) | Section 2: "`N = {1, ..., n}` is the set of players"; a game whose players have costs and a maximum cost `max_{i in N} c_i(A)` | `Game.Valid.numPlayers_pos` | [x] |
| a player without strategies (`Σ_i = ∅`) | Section 2: "a pure strategy profile `A = (A_1, ..., A_n)` is a vector of strategies, one for each player" | `Game.Valid.strategies_nonempty` | [x] |
| a negative slope `a_e < 0` | Section 2: "`f_e(k) = a_e k + b_e` for nonnegative constants `a_e` and `b_e`"; Section 1.1: "for nonnegative `a` and `b`" | `Game.Valid.slope_nonneg` | [x] |
| a negative constant term `b_e < 0` | same passages | `Game.Valid.intercept_nonneg` | [x] |

Not excluded, because the source's model has them (see "Open choices"): no
facilities, the empty set as a strategy, facilities with `a_e = b_e = 0`, and
non-integer coefficients.

## Definitions

| Item | Source (equation or theorem number) | Status | Notes |
|---|---|---|---|
| `Game`: `numPlayers`, `numFacilities`, `strategies : Fin n → Finset (Finset (Fin m))`, `slope`, `intercept` | Section 2, the tuple `(N, E, (Σ_i), (f_e))`, `Σ_i ⊆ 2^E`, `f_e(k) = a_e k + b_e` | [x] | players `0, ..., n-1` for the source's `1, ..., n`; `E = Fin m` is finite |
| `Game.Valid` | Section 2 (see the table above) | [x] | four fields, nothing else |
| `Game.Profile`, `Game.IsProfile` | Section 2: "`A = (A_1, ..., A_n)` ... one for each player", `A_i ∈ Σ_i` | [x] | `Profile` is any assignment of facility sets; `IsProfile` requires `A_i ∈ Σ_i` |
| `Game.load` | Section 2: "`n_e(A)` is the number of the players using `e` in `A`" | [x] | `#{i : e ∈ A_i}` |
| `Game.latency` | Section 2: `f_e(k) = a_e k + b_e` | [x] | `k` is a natural number cast to `ℝ` |
| `Game.cost` | Section 2: `c_i(A) = Σ_{e ∈ A_i} f_e(n_e(A))` | [x] | |
| `Game.deviate` | Section 2: `(A_{-i}, S)`, "the strategy profile produced if just player `i` deviates from `A_i` to `S`" | [x] | `Function.update A i S` |
| `Game.IsPureNash` | Section 2: `∀ i ∈ N, ∀ S ∈ Σ_i, c_i(A) ≤ c_i(A_{-i}, S)` | [x] | pure, weak inequality, deviations only to the player's own strategies; requires `IsProfile A` |
| `Game.sumCost` | Section 2: `Sum(A) = Σ_{i ∈ N} c_i(A)` | [x] | |
| `Game.maxCost` | Section 2: `Max(A) = max_{i ∈ N} c_i(A)` | [x] | `⨆ i, c_i(A)` over the finite set `Fin n`; the maximum when `n ≥ 1` |
| `Game.IsSymmetric` | Section 2: "symmetric ... if all the players have the same strategy set: `Σ_i = Σ`" | [x] | |
| `family` | | [x] | `Inst := Game`, `valid := Game.Valid` |
| `sumExceeds G r` | Section 2: `PA = sup_{A Nash} Sum(A)/opt`, `opt = min_{P ∈ Σ} Sum(P)` | [x] | `∃ A` pure Nash, `∃ P` profile, `r * Sum(P) < Sum(A)`; for `r ≥ 0` the same as `r * opt < Sum(A)`, since `opt` is attained. Weaker as `r` decreases because `Sum(P) ≥ 0` on valid games |
| `maxExceeds G r` | Section 2: "Similarly, we define the price of anarchy for the maximum social cost" | [x] | the same with `Max`; the optimum is the profile that minimises `Max`, as "Similarly" reads, and as Theorem 5's proof uses it ("`P` an optimal strategy profile ... `Max(P)`") |

## Statements

"N" in the paper is the number of players, `numPlayers`. Every `NeverExceeds`
is paired with a `Witness` for the same condition (`AGENTS.md`, rule 2).

| Item | Source | Status | Notes |
|---|---|---|---|
| `Stmt_nonempty`: `Witness family (fun _ => True)` | non-emptiness target | [x] | e.g. one player, one facility, `Σ_0 = {{0}}`, `a = 1`, `b = 0` |
| `Stmt_sumUpperBound`: `NeverExceeds family True sumExceeds (5/2)` | Theorem 1 | [x] | every pure Nash `A` and every profile `P`: `Sum(A) ≤ 5/2 Sum(P)` |
| `Stmt_sumLowerBound`: `∀ N ≥ 3, ExceedsInLimit (numPlayers = N) sumExceeds (5/2)` | Theorem 2 | [x] | "linear congestion games with 3 or more players with pure price of anarchy ... equal to 5/2"; the proof builds one game for each `N ≥ 3` |
| `Stmt_symmetricSumUpperBound`: `∀ N ≥ 1, NeverExceeds (symmetric ∧ numPlayers = N) sumExceeds ((5N-2)/(2N+1))` | Theorem 3 | [x] | |
| `Stmt_symmetricSumLowerBound`: `∀ N ≥ 1, ExceedsInLimit (symmetric ∧ numPlayers = N) sumExceeds ((5N-2)/(2N+1))` | Theorem 4 | [x] | the construction (`α_1 = N+2`, `α_2 = 2`) works for every `N ≥ 1` (checked by brute force for `N = 1..4`) |
| `Stmt_maxUpperBound`: `∃ C, ∀ N ≥ 1, NeverExceeds (numPlayers = N) maxExceeds (C √N)` | Theorem 5 | [x] | `O(√N)` as one constant for all `N ≥ 1`; equivalent to "for large `N`" because each fixed `N` has a finite price of anarchy (at most `5N/2`, from Theorem 1). The proof gives `C = 1 + √(5/2)` |
| `Stmt_maxLowerBound`: `∀ k ≥ 2, ExceedsInLimit (numPlayers = k^2-k+1) maxExceeds k` | Theorem 6 | [x] | the theorem says `Ω(√N)`; its proof gives ratio exactly `k` for `N = k^2-k+1` players, which is what is stated (see "Open choices") |
| `Stmt_symmetricMaxUpperBound`: `NeverExceeds symmetric maxExceeds (5/2)` | Theorem 7 | [x] | |
| `Stmt_symmetricMaxLowerBound`: `∀ N ≥ 3, ExceedsInLimit (symmetric ∧ numPlayers = N) maxExceeds ((5N+1)/(2N+2))` | Theorem 8 | [x] | the theorem gives no range of `N`; see "Open choices" |

The lower bounds use `ExceedsInLimit` because each construction attains its
ratio exactly, and `exceeds` is strict (`Core.lean`): attaining `ρ` exceeds
every `r < ρ`. `Exceeds` at `ρ` itself would claim more than the paper.

### Upper bounds for affine latencies

[CK05] proves Theorems 1, 3, 5 and 7 for `f_e(k) = k` and says that the proofs
"directly extend to the general case" (Section 1.1) and "work for nonzero
`b_e`'s as well" (Section 2). The calibration targets are stated for affine
latencies, which is the paper's claim. The extensions check out:

*   Theorem 1: `Sum(A) ≤ Σ_e n_e(P) (a_e (n_e(A)+1) + b_e)`, and Lemma 1 on
    the `a_e` terms gives
    `≤ 1/3 Σ a_e n_e(A)^2 + 5/3 Σ a_e n_e(P)^2 + Σ b_e n_e(P)
    ≤ 1/3 Sum(A) + 5/3 Sum(P)`, since
    `Sum(X) = Σ_e (a_e n_e(X)^2 + b_e n_e(X))`.
*   Theorem 3: summing the deviations to every `P_j` gives
    `Sum(A) ≤ Σ_e [a_e ((N-1)/N n_e(P)(n_e(A)+1) + 1/N n_e(P)) + b_e n_e(P)]`;
    Lemma 1 and `(5N-2)/(3N) ≥ 1` give
    `(2N+1)/(3N) Sum(A) ≤ (5N-2)/(3N) Sum(P)`.
*   Theorem 5: `c_1(A) ≤ Σ_{e ∈ P_1} (a_e + b_e) + Σ_{e ∈ P_1} a_e n_e(A)
    ≤ c_1(P) + √(Σ_{P_1} a_e · Σ_e a_e n_e(A)^2) ≤ (1 + √(5N/2)) Max(P)`,
    by Cauchy-Schwarz and Theorem 1.
*   Theorem 7: `N c_1(A) ≤ Σ_e n_e(P) f_e(n_e(A)+1) ≤ 1/3 Sum(A) + 5/3 Sum(P)
    ≤ 5/2 Sum(P) ≤ 5/2 N Max(P)`.

A random search over 20,000 small games with affine coefficients found no
violation of Theorems 1, 3, 5 (with `1 + √(5N/2)`) and 7.

## Open choices made by the Modeler

*   **Scope**: pure Nash equilibria and linear (affine) latencies only, as
    described above. The mixed equilibria of Section 5 and the polynomial
    latencies of Section 4 are left out.
*   **Finite facility set**: `E = Fin m`. [CK05] says "`E` is a set of
    facilities"; the title's "finite" and every sum over `E` in the proofs
    assume it finite.
*   **No facilities, empty strategies, zero latencies are allowed.** The
    source has `Σ_i ⊆ 2^E` and `a_e, b_e ≥ 0`, so the empty strategy and
    `f_e ≡ 0` are in its model; `m = 0` too. Such games have cost `0`
    somewhere; `sumExceeds`/`maxExceeds` use no division, so they do not
    break the price of anarchy: when the optimum costs `0`, every pure Nash
    equilibrium costs `0` as well.
*   **Real coefficients**: `a_e, b_e ∈ ℝ`. The source speaks of "nonnegative
    constants" and of "when `a_e` is not an integer".
*   **Price of anarchy through `exceeds`**: "some pure Nash `A` and some
    profile `P` with `r · Cost(P) < Cost(A)`", in place of a ratio with
    `opt`. Equal for `r ≥ 0`; all bounds stated are positive.
*   **Theorem 5** is stated as the `O(√N)` of its statement, with one
    constant `C` for all `N ≥ 1`, not as the explicit constant of its proof.
*   **Theorem 6** is stated for the `N = k^2 - k + 1` of its proof, `k ≥ 2`,
    with ratio exactly `k = √N + O(1)`. Its statement `Ω(√N)` for every `N`
    would need padding the construction with extra players, which the paper
    does not do. `k = 1` (one player, ratio `1`) is true but left out, since
    the construction's `⌈(i-1)/(k-1)⌉` needs `k ≥ 2`.
*   **Theorem 8** is stated for `N ≥ 3`. The theorem names no range. The
    construction needs `(N-3) α_1 = (N-2)(N+5)/2 α_2` and a positive optimal
    cost `(N-1) α_1 + C(N-1,2) α_2`; both hold exactly when `N ≥ 3` (for
    example `α_1 = (N-2)(N+5)`, `α_2 = 2(N-3)`; for `N = 3`, `α_2 = 0`). For
    `N = 1` the value `3/2` is false, and for `N = 2` the paper proves
    nothing. Checked by brute force for `N = 3, 4, 5`.
*   **Theorem 2** is stated for every `N ≥ 3`, as its proof constructs ("We
    will construct a congestion game for `N ≥ 3` players"). The parenthetical
    remark that the price of anarchy is exactly `2` for `N = 2` is not a
    numbered result and is not stated.
*   **Theorems 3 and 4** are stated for every `N ≥ 1`. For `N = 1` the value
    is `1`, which is right for one player.
*   **Network congestion games**: the remarks after Theorems 2 and 6 that
    the constructions can be made network games are not stated.

## Formulas that could not be read cleanly from the source

The text was extracted from the PDF; stacked fractions and some symbols are
garbled. Readings taken:

*   Lemma 1 prints as "`β(α + 1) ≤ 5/3 α² + 1/3 β²`" in the extracted text.
    That reading is false (`α = 0`, `β = 1`). Its use in Theorem 1 reads
    `Σ n_e(P)(n_e(A) + 1) ≤ 1/3 Σ n_e(A)² + 5/3 Σ n_e(P)²`, so the lemma is
    `β(α + 1) ≤ 1/3 α² + 5/3 β²`. Not part of any statement.
*   Theorem 5's proof ends with "`c_1(A) ≤ (1 + 5/2 N) Max(P)`" with a lost
    square root; from the line before it reads `(1 + √(5N/2)) Max(P)`. Only
    the docstring of `Stmt_maxUpperBound` uses it.
*   Theorem 6's alternative strategy prints as "`A_i = {f_{1, i-1 k}}`"; the
    construction (each `f_{1,ℓ}` shared by `k-1` players) needs
    `f_{1, ⌈(i-1)/(k-1)⌉}`. Only the docstring uses it.
*   Theorem 8's proof prints "for all `j = 1`" and "for all `j, k = 1`"; the
    construction needs `j ≠ 1` and `j, k ≠ 1`.
*   Section 2 says `f_e` is "associated with facility `j`", a typo for `e`.

## Reviewer note (2026-12-02)

All 27 items approved on mathematical grounds. Minor typos in [CK05]:

* Theorem 3 (p. 69): the prose reverses the Nash inequality; the displayed inequality is correct.
* Theorem 6 (p. 70): the denominator in the alternative strategy's facility index should be `k-1`, not `k`.

These do not affect the formal statements.

Reviewer: Chi Zhao  Date: 2026-12-02
