Written by an agent (Reviewer, run `20261205T124714Z-reviewer-claude-code-b2b4`), not reviewed by a human.

# Review of the survey of `pollution_shapley`

This review covers the five questions in `domains/pollution_shapley/frontier.md`. Four of them
are in the register `questions.json`: `convex_game_binding_emissions`,
`irrational_behavior_proof`, `stock_dependent_feedback_equilibria` and
`minimax_characteristic_function`. I keep all four and note below what is wrong with them. One
question is new: `coalitional_irrational_behavior_proof`. I drop it.

What I read: `AGENTS.md`, `agents/review_examples/negative_examples.md`, the sealed `Setup.lean`,
`findings.md`, the statement files of the three claims, the four challenges (the
`convex_game_binding_emissions` challenge is still a draft; the other three are sealed), and
`result.json`, `summary.md` and `review.md` of `price_of_anarchy`, `shapley_side_payments` and
`minimax_shapley_shift`. My web searches looked for convexity and core results, corner solutions
and binding emission bounds in follow-ups of [PZ03], for Yeung's condition applied to coalitions,
and for multiple Markov perfect equilibria in linear-state pollution games. My scratch scripts are
in my run directory, `scratch/`.

## A short argument that answers three of the questions

All three steps below are my own work and have not been checked in Lean. I checked steps 1 and 2
in exact rational arithmetic (scripts `scratch/game.py`, `scratch/secdiff.py` and
`scratch/minimax.py`).

**1. Closed form.** Let $a = \pi / (\gamma (\rho + \delta))$ and $x_{i} = \bar{e}_{i} / a$. Fix a
coalition $K$ with $k = |K|$, and let the outsiders emit their Nash emissions
$e_{j}^{N} = \max(0, \bar{e}_{j} - a)$ (`isConstantFNE_iff`). One unit emitted at time $\tau$ adds
$k \pi / (\rho + \delta)$ to the discounted damage of $K$. So the problem of $K$ separates
pointwise, and member $i$ emits $\max(0, \bar{e}_{i} - k a)$. This gives

$v(K, S, t) = \frac{k \pi}{\rho + \delta} S + \frac{\gamma a^{2}}{\rho} c(K)$, where
$c(K) = \sum_{i \in K} h(x_{i}, k) + k \sum_{j \notin K} (x_{j} - 1)_{+}$ and
$h(x, k) = \int_{0}^{k} (x - s)_{+} ds$.

The same formula with $k = 1$ is the Nash cost $F_{i}$, so it also covers the singletons of
`charFun`. Under `InteriorEmissions` it reduces to a function of $k$ alone, as the survey says.

**2. Convexity for costs in every valid game.** The stock term is additive. So convexity means
that every second difference of $c$ is $\le 0$. For a coalition $K$ with $k = |K|$ and two
players $i \ne l$ outside $K$, an exact computation gives

$c(K{+}i{+}l) - c(K{+}i) - c(K{+}l) + c(K) = \sum_{m \in \{i, l\}} \bigl[\int_{k+1}^{k+2} (x_{m} - s)_{+} ds - (x_{m} - 1)_{+}\bigr] - \sum_{j \in K} \int_{k}^{k+1} \bigl[(x_{j} - s)_{+} - (x_{j} - s - 1)_{+}\bigr] ds .$

Both sums make the expression $\le 0$:

*   In the first sum, $\int_{k+1}^{k+2} (x - s)_{+} ds \le (x - k - 1)_{+} \le (x - 1)_{+}$.
*   In the second sum, every integrand is $\ge 0$.

So $\Gamma(S, t)$ is convex for costs in every valid game and every subgame, whether or not a
bound binds.

The identity holds exactly on 3000 random rational instances with $n \le 7$. An exhaustive search
on a grid ($n = 2, 3$) and a random search ($n = 4, 5$) found no nonconvex game and no game in
which the Shapley value leaves the core.

**3. Consequences.**

*   By Shapley (1971/72), *Cores of convex games*, the Shapley value of a convex game lies in its core. For
    costs, this means $\sum_{i \in K} \varphi_{i} \le v(K)$ for every $K$.
*   I checked the survey's reduction. $v(K, \cdot, t)$ and $\sum_{i \in K} \varphi_{i}$ are both
    affine in $S$ with the same slope $k \pi / (\rho + \delta)$, and neither depends on $t$. So
    their difference $D_{K}$ is a constant. By the time consistency of the IDP, Yeung's
    condition for $K$ becomes $D_{K} \ge e^{-\rho t} D_{K}$ for all $t \ge 0$, which holds if and
    only if $D_{K} \ge 0$. So the condition holds for every $K$, singletons included.
*   The von Neumann-Morgenstern cost game is
    $c(K) + k \sum_{j \notin K} \min(x_{j}, 1)$. Its added term has second difference
    $-\min(x_{i}, 1) - \min(x_{l}, 1) \le 0$, so that game is convex too.

As far as I could tell, none of this is published. Each step, though, is a standard computation:

*   a linear-state value function;
*   second differences;
*   Shapley's theorem on convex games.

## `coalitional_irrational_behavior_proof` (new)

*   **Open.** No. I found no publication that treats the binding case. But a standard argument
    answers the question, yes for every valid game: the survey's own reduction to core membership
    plus steps 2 and 3 above. Even without step 2, the question is a corollary of the registered
    `convex_game_binding_emissions` and Shapley (1971/72). The survey itself says so ("A
    positive answer to `convex_game_binding_emissions` would then give it"), so as a separate
    entry it adds nothing to the register.
*   **Its bounds.** I could not read the cited lower bound, Yeung, Petrosyan, Zhuk and Iljina
    (2010), (16) to (21). Its reported form, $(n - k)(n + k - 2) \ge 0$, agrees with my interior
    computation: $c(K) = k \sum_{j} x_{j} - k^{3}/2 - k n + k^{2}$ and $\varphi = c(I)/n$ give
    exactly that inequality for $|K| = k$.
*   **Precise / this model.** Yes on both: it is stated with `charFun`, `idp` and `coopStock`.
*   **Decision.** Drop it. A standard argument answers it, and it is a corollary of a registered
    question.

## `convex_game_binding_emissions` (registered, kept)

*   **Open.** I found no publication on it, and the survey's searches agree. But the argument in
    step 2 above answers it **yes** in a few lines, for every valid game and every $n$.
*   **What the next survey should fix.** Report the question as answerable by the
    second-difference computation, not as open with "none known" on both sides. The calibration's
    own proof of the interior case is already a second-difference computation, so trying the same
    computation with the cut-offs was the obvious next step.
*   **Why it still ranks high.** A Lean proof would be a correct and useful result. It extends
    Proposition 2 of [PZ03] to the whole model. With Shapley (1971/72) and the reduction above,
    it implies `irrational_behavior_proof`, the coalitional version and, through step 3,
    `minimax_characteristic_function`. Its novelty is modest, though: a referee would probably
    call it incremental.
*   **Bounds.** The lower bound ([PZ03], Proposition 2, for every $n$ under the interior
    condition) matches `findings.md` and the sealed calibration target `convexGame`.
*   **Precise.** Yes. Its draft challenge states it on the Setup.

## `irrational_behavior_proof` (registered, kept)

*   **Open.** It is not settled in print for the binding case, but it is a special case of the
    argument above. The reduction makes it equivalent to individual rationality,
    $\varphi_{i} \le F_{i}$, which convexity, through the core, gives.
*   **What the next survey should fix.** Say that it follows from
    `convex_game_binding_emissions`, and from step 2 above. Do not present it as an independent
    open question.
*   **Bounds.** Iljina and Kozlovskaya (2010), (26) and (27), and Yeung (2006): I read neither, so
    the citations are unverified. The reported reading of (27), $n^{2}/2 \ge n - 1/2$, is
    equivalent to $(n - 1)^{2} \ge 0$. It agrees with the case $k = 1$ of my interior
    computation and with Yeung, Petrosyan, Zhuk and Iljina (2010), (21), as the survey says.
*   **Precise / this model.** Yes. Its sealed challenge states it, with the existence conjuncts.

## `minimax_characteristic_function` (registered, kept)

*   **Open.** I found no publication for this model. The survey's own argument, that outsiders
    emit $\bar{e}_{j}$ and the added term is a cut function with nonnegative weights, is correct.
    I rechecked it in step 3. Together with step 2, it answers the question yes in every valid
    game. An exact search ($n \le 6$, 2550 rational instances) found no nonconvex von
    Neumann-Morgenstern game.
*   **What the next survey should fix.** Say that it reduces to `convex_game_binding_emissions`,
    and that the answer is expected to be positive by a short argument. Its upper bound, "none
    known for this model, by the same searches", should say that no counterexample can exist if
    step 2 is right.
*   **Bounds.** I did not read Gromova, Marova and Gromov (2020) for this review. Their model
    (finite horizon, no discounting, interior controls) is not the Setup's, as the survey says,
    so the citation does not affect the decision.
*   **Our claims.** The text on `minimax_shapley_shift` is accurate: an INCREMENTAL claim, which
    does not bear on convexity.

## `stock_dependent_feedback_equilibria` (registered, kept)

*   **Open.** Yes, as far as I can tell. This is the only question here that the computations
    above do not touch. The literature on nonlinear Markov perfect equilibria is large: Tsutsui
    and Mino (1990), Dockner and Long (1993), and later work up to Jaakkola and Wagener.
    Multiplicity there comes mostly from damage quadratic in the stock. The Setup has linear
    damage $\pi S$ and bounded controls, and the survey found no treatment of that case; nor did
    I. Y. Cai, A. Xepapadeas and A. de Zeeuw, *Solving Nash equilibria in nonlinear differential
    games for common-pool resources*, arXiv:2506.06646 (v2, 2026), is a candidate source, but a
    fetch agent read its introduction and Sections 2 to 4 for me and found that it is not one:
    *   its model is the lake game, with log utility, quadratic damage and nonlinear dynamics;
    *   its equilibria are numerical.

    Its introduction (footnote 4) cites Wirl (2007) for conditions under which multiple
    equilibria arise in a one-dimensional pollution game, which the footnote describes with a linear transition and a quadratic external cost. I could not check that model. The next
    survey should read Wirl (2007) and Dockner and Wagener (2014) for whether they cover a linear
    damage.
*   **A hint, not checked in Lean.** In the symmetric interior region, a stationary equilibrium
    with costate $p(S) = V'(S)$ must solve
    $((\rho + \delta) p - \pi) = p' \, (n \bar{e} - \delta S - (2n - 1) p / \gamma)$. Its
    nonconstant solutions are singular where the bracket vanishes. So an equilibrium valid on all
    of $[0, \infty)$ has to leave the interior region, with an emission at $0$ or $\bar{e}$. This
    suggests that the bounds of the Setup decide the answer, and that the question is not
    routine.
*   **Bounds.** I did not verify the citations of Jaakkola and Wagener (2026 and 2020) or of
    Boucekkine et al. (2025): I read neither text in full. The survey's account of why each one
    does not apply (Assumption 4.3 fails for linear decay and damage; Proposition 2.14 assumes no
    control constraints) is plausible, but I have not checked it.
*   **Precise.** The first part is stated in the sealed challenge, with locally Lipschitz
    strategies. The second part ("what are the characteristic function, the Shapley value and its
    IDP built on one of them, and is the cooperative game still convex?") is not precise enough
    to state on the Setup: it needs a new characteristic function, as the survey says under
    "Beyond the Setup".
*   **What the next survey should fix.** Split the second part off as a conditional question once
    the first is answered. Say that the sealed challenge covers only Lipschitz strategies.
*   **Importance.** It ranks first. A yes answer would make the source's Shapley value depend on
    a choice of equilibrium, which [PZ03], Section 4.2, raises but does not settle; a no answer
    would be a uniqueness theorem for linear-state games with bounded controls. Either way it is
    a real result in dynamic games, not a computation on closed forms.

## On the proposal

The proposal is shared definitions of the Nash emissions and of the cut-off coalition emissions,
in a file that statements may import. It is sensible. The closed form in step 1 would be the
natural content of that file.

## Sources I could not read

*   Yeung, Petrosyan, Zhuk and Iljina (2010), Contributions to Game Theory and Management 3,
    431-440.
*   Iljina and Kozlovskaya (2010), Contributions to Game Theory and Management 3, 171-181.
*   Yeung (2006), International Game Theory Review 8(4).
*   Jaakkola and Wagener (2026, 2020).
*   Boucekkine et al. (2025).
*   Gromova, Marova and Gromov (2020).
*   E. Gromova, *The Shapley value as a sustainable cooperative solution in differential games of
    three players*, Springer chapter, https://doi.org/10.1007/978-3-319-43838-2_4. A search result
    showed that it relates Yeung's conditions to a strongly time-consistent core. The publisher's
    page requires a login, so I could not check whether it already proves core membership or
    convexity in a pollution game with binding bounds. If it does, the grade of a claim on
    `convex_game_binding_emissions` would drop. The decision to drop
    `coalitional_irrational_behavior_proof` does not depend on it.

None of these changes a keep or drop decision above.

## Order

```json
[
  {"id": "stock_dependent_feedback_equilibria", "verdict": "keep"},
  {"id": "convex_game_binding_emissions", "verdict": "keep"},
  {"id": "irrational_behavior_proof", "verdict": "keep"},
  {"id": "minimax_characteristic_function", "verdict": "keep"},
  {"id": "coalitional_irrational_behavior_proof", "verdict": "drop", "reason": "A standard argument answers it yes for every valid game: the survey's reduction to core membership, convexity of the cost game by a short second-difference computation, and Shapley (1971/72); it is in any case a corollary of the registered convex_game_binding_emissions."}
]
```

## Merged order

Written by the survey pipeline: the order of `frontier.md` is the sum of each question's places in the survey's order and in this review's, ties by the survey's.

| Question | Survey | Review | Now |
|---|---|---|---|
| `convex_game_binding_emissions` | 1 | 2 | 1 |
| `stock_dependent_feedback_equilibria` | 2 | 1 | 2 |
| `irrational_behavior_proof` | 4 | 3 | 3 |
| `minimax_characteristic_function` | 5 | 4 | 4 |

Dropped, and not numbered:

*   `coalitional_irrational_behavior_proof`: A standard argument answers it yes for every valid game: the survey's reduction to core membership, convexity of the cost game by a short second-difference computation, and Shapley (1971/72); it is in any case a corollary of the registered convex_game_binding_emissions.
