Written by an agent (Reviewer, run `20261208T222947Z-reviewer-claude-code-d206`), not reviewed by a human.

# Review of the survey of `pollution_shapley`

This review covers the five questions in `domains/pollution_shapley/frontier.md`.

*   **Registered.** One is in the register `questions.json`: `convex_game_binding_emissions` (Q8). I keep it and say below what is wrong with it.
*   **New.** Four are new:
    *   `constant_equilibrium_worst_feedback`;
    *   `price_of_stability_feedback`;
    *   `shapley_stock_dependent_equilibrium`;
    *   `stationary_feedback_equilibria_set`.

    I keep all four. One of them, `shapley_stock_dependent_equilibrium`, has a defect that the next survey should fix.

The survey correctly leaves out the registered Q9, Q10 and Q11: the verified solutions `irrational_behavior_proof_proof`, `stock_dependent_feedback_equilibria_proof` and `minimax_characteristic_function_proof` answer them.

## What I read and did

**Files.** I read:

*   `AGENTS.md` and `agents/review_examples/negative_examples.md`;
*   the sealed `Setup.lean` and `findings.md`;
*   the statement files of the claims;
*   the challenges `stock_dependent_feedback_equilibria` and `convex_game_binding_emissions`;
*   the proofs of the solutions `minimax_characteristic_function_proof` and `irrational_behavior_proof_proof`, and `Lemmas/Value.lean` (`charFun_eq`, `isConstantFNE_iff`);
*   the summaries of the results of the domain;
*   the earlier agent review of the survey, which this file replaces.

**Sources.** I read the cited texts with `pdftotext`:

*   Jaakkola and Wagener, RES manuscript MS34934, Section 4: the model, Lemma 4.1, Theorems 4.6 to 4.9, footnote 36, Table 1 and Figure 8;
*   Benchekroun and Taherkhani, CIREQ Cahier 03-2013, Section 2 and Remark 2;
*   Boucekkine et al., arXiv:2501.01749, Proposition 2.14 and the start of its proof.

**Searches.** My web searches covered:

*   nonlinear or multiple Markov perfect equilibria with linear damage and bounded emissions;
*   a Shapley value or a characteristic function built on a nonlinear Markov equilibrium;
*   the price of stability in pollution differential games;
*   Pareto rankings of equilibria in linear-state games with constrained controls.

None found a paper that answers one of the questions.

**Computations.** Scratch files are in my run directory: `scratch/check.py`, run with sympy, and `pdfs/` for the extracted texts.

### A structural fact that bears on four questions (my own, not checked in Lean)

**The equation.** In the symmetric game, let $p = V'(S)$ be the marginal cost of the stock to a player, and write $a = \pi / (\gamma (\rho + \delta))$. Where a stationary equilibrium is interior and smooth, the envelope condition of the HJB equation is

$$(\rho + \delta) p - \pi = p' \bigl( n \bar{e} - \delta S - (2n - 1) p / \gamma \bigr).$$

**It is an exact linear saddle.** Let $p^{*} = \pi / (\rho + \delta)$ and $S^{*} = (n \bar{e} - (2n - 1) a) / \delta$. With $q = p - p^{*}$ and $s = S - S^{*}$, the equation becomes

$$(\rho + \delta) q = q' \bigl( -\delta s - (2n - 1) q / \gamma \bigr),$$

exactly, not only to first order (`scratch/check.py`). So the interior candidates are the trajectories of a linear saddle with eigenvalues $-\delta$ and $\rho + \delta$. Exactly two of them pass through the singular point $(S^{*}, p^{*})$:

*   the constant equilibrium $q = 0$;
*   the line $q = -\gamma (\rho + 2\delta) s / (2n - 1)$, an affine strategy that increases in the stock with slope $(\rho + 2\delta) / (2n - 1)$.

Every other trajectory satisfies $q^{\delta} (s + (2n - 1) q / (\gamma (\rho + 2\delta)))^{\rho + \delta} = \text{const}$. It can be the graph of a strategy only between two crossings of the singular line. A trajectory never touches $q = 0$ away from $S^{*}$.

**The verified example fits this.** The equilibrium of `stock_dependent_feedback_equilibria_proof` has $S^{*} = 1/2$ and $p^{*} = 1/2$. It is the affine branch below $S^{*}$, glued to the constant branch above it. Its cost is below the constant one by exactly $(2S - 1)^{2} / 8$, as the survey says.

**What this suggests.** Compare Boucekkine et al., Proposition 2.14: no control constraints gives at most one affine MPE. Here the emission bounds and the gluing at $S^{*}$ are what make room for the other equilibria. A characterisation in the manner of Jaakkola and Wagener, Theorem 4.7, looks within reach: integrate in closed form, then glue the pieces at the bounds.

## `stationary_feedback_equilibria_set` (new, kept)

*   **Open.** Yes, as far as I can tell. My searches found no characterisation of the Markov perfect equilibria of a linear-state pollution game with bounded emissions.
    *   Jaakkola and Wagener characterise the symmetric continuous-value equilibria for quadratic damage $x^{2}/2$. I checked their model: $u = \alpha a - \beta a^{2}/2 - \gamma x^{2}/2$, with $A = [0, 1]$ and $\alpha = \beta = \gamma = 1$.
    *   Their Lemma 4.1 says that their game has a unique continuous equilibrium. In this model, the verified solution exhibits a Lipschitz equilibrium that is not the constant one, so the structure differs and the question is not a corollary of theirs.
    *   They cite Bernhard (2024) and Rowat (2007) on whether nonlinear MPE make sense when the state or the controls are constrained. The next survey may want to read those two.
*   **Its bounds.** Both citations are right:
    *   Jaakkola and Wagener, Theorem 4.7: piecewise-differentiable strategies with finitely many jumps; conditions (i) to (iii), read.
    *   Boucekkine et al., Proposition 2.14: affine $f$, no state or control constraints, $h_{i}$ depending only on $(t, u_{i})$ and strictly concave **and coercive**, at most one MPE among time-dependent affine feedbacks; read. The survey omits "coercive", a small point.
*   **Precise.** Yes, for a question with `No statement yet.`:
    *   which games: all valid games;
    *   which property: `IsStationaryFNE ∧ DependsOnStock`;
    *   what it asks for: a characterisation of the set of such equilibria, and of the games that have one.
*   **This model.** Yes. It uses the sealed challenge's definitions on the Setup.
*   **For the next survey.**
    *   The saddle structure above makes a closed-form characterisation plausible. It is a hint, not a source that proposes an answer.
    *   A first statable step is the existence of a stock-dependent equilibrium for every $n \ge 2$. The verified solution has $n = 2$ only, and both `shapley_stock_dependent_equilibrium` and `price_of_stability_feedback` need $n \ge 3$ instances.
*   **Importance.** First. An answer settles `constant_equilibrium_worst_feedback` and gives `price_of_stability_feedback`. It is also the analogue, for linear damage with bounds, of the central result of a 2026 RES paper.

## `constant_equilibrium_worst_feedback` (new, kept)

*   **Open.** Yes, as far as I can tell. The nearest results are both for quadratic damage, where the worst equilibrium is the linear one:
    *   Jaakkola and Wagener, Theorem 4.6, symmetric strategies only (their footnote 32);
    *   Wirl (1996), as their footnote 36 reports it.

    With linear damage the linear equilibrium is the constant one, so this is the direct analogue. No standard argument settles it:
    *   the saddle above has a branch with $q < 0$, emissions above the Nash emissions, where every player's cost would exceed the constant one;
    *   whether that branch can be completed to an equilibrium on all of $[0, \infty)$ is exactly the open part.

    For instance, the branch above $S^{*}$ cannot run into the region where everyone emits $\bar{e}$ and stay there. In that region the value has slope $\pi / (\rho + \delta) > 0$, which contradicts emitting at the upper bound. Other gluings remain.
*   **Its bounds.** The citations are right:
    *   Theorem 4.6 reads "the piecewise linear Markov-perfect equilibrium strategy ϕ1 achieves the lowest possible payoff compared to all other continuous value equilibrium strategies";
    *   footnote 36 reads "Compare this to Wirl (1996), who considers a situation where there are multiple continuous MPEs and who shows that the linear equilibrium achieves the lowest payoff of all continuous MPEs".

    I did not read Wirl (1996) or Dockner and Long (1993); both are marked "not read" in the survey. I rechecked the example's costs: $1/2 + S - S^{2}/2$ against $5/8 + S/2$, with difference $(2S - 1)^{2}/8 \ge 0$.
*   **Precise.** Yes. It is stated with `playerCost`, `isConstantFNE_iff` and `IsStationaryFNE`, and it names what a proof and a refutation are.
    *   The question covers asymmetric $\phi$ and asks it player by player. That is stronger than Jaakkola and Wagener's symmetric result, which the next survey should say.
    *   A Lean statement uses `Holds` over the valid games, and needs a `Witness` of a game with a stock-dependent equilibrium. The verified solution provides one.
*   **This model.** Yes.
*   **Importance.** Second. A yes would say that every Lipschitz feedback equilibrium weakly Pareto-dominates the benchmark of [PZ03]. Then the Shapley value of [PZ03] is built on the worst noncooperative outcome, which bears directly on Section 4.2 of the source. A no would give an equilibrium worse than the benchmark.

## `price_of_stability_feedback` (new, kept)

*   **Open.** Yes, as far as I can tell. I found no price of stability for a pollution differential game.
*   **Its bounds.** The bounds and citations are right:
    *   **Upper bound.** It follows from `price_of_anarchy`: $n^{2}/(2n - 1)$, attained at the constant equilibrium, and $(2n^{2} - 2n + 1)/n^{2}$ under `InteriorEmissions`, as its summary states.
    *   **Jaakkola and Wagener.** The value envelope is Theorem 4.8. The calibration has $N = 5$ (Table 1). The text says "the value envelope reaches between 80% and 100% of the first best solution". All read.
    *   **What would move the bounds.** In the games that attain $n^{2}/(2n - 1)$, $\bar{e}_{i} = (2 - 1/n) a$, the singular stock is $S^{*} = 0$ (`scratch/check.py`). So the branch of the verified example, which lowers costs only below $S^{*}$, has no room there. In nearby games with small $S^{*} > 0$ its gain at $S = 0$ is small.

    This hints that the price of stability may equal the price of anarchy. Proving that needs the characterisation, so it is a hint, not an answer.
*   **Precise.** Almost. The ratio is $0/0$ when every $\bar{e}_{i} = 0$ and $S = 0$: then every cost is $0$, and $v(I, 0, t) = 0$. The statement should be multiplicative, total cost $\le c \cdot v(I)$, as `price_of_anarchy` presumably is, or exclude that case. This is for the next survey and does not justify a drop.
*   **This model.** Yes.
*   **Importance.** Third. It is a quantitative sharpening that depends on the characterisation.

## `shapley_stock_dependent_equilibrium` (new, kept)

*   **Open.** Yes, as far as I can tell. My search found:
    *   characteristic functions on a unique or linear equilibrium;
    *   the von Neumann-Morgenstern threat;
    *   the "η-characteristic function" (arXiv:1907.07528, found in a search result, not read).

    None of these builds a characteristic function on a nonlinear Markov equilibrium of this model.
*   **Its bounds.** Its only lower bound is [PZ03], Proposition 2, for constant $\phi$, which `findings.md` and the calibration support. The quotation from Section 4.2 agrees with the challenge `stock_dependent_feedback_equilibria`, which quotes the same passage. I did not reopen [PZ03] for this review.
*   **Defect for the next survey.** The suggested refutation cannot work, and the question is empty for $n = 2$.
    *   For two players the only nontrivial instance of convexity is $v_{\phi}(I) + v_{\phi}(\emptyset) \le v_{\phi}(\{1\}) + v_{\phi}(\{2\})$.
    *   $v_{\phi}(\{i\})$ is player $i$'s cost along $\phi$, because $\phi$ is an equilibrium and its own path is a deviation.
    *   $v_{\phi}(I)$ is the unconstrained minimum of the total cost.
    *   So the inequality holds for every equilibrium $\phi$, and the $n = 2$ equilibrium of `stock_dependent_feedback_equilibria_proof` is no candidate.

    The question has content only for $n \ge 3$. No stock-dependent equilibrium with $n \ge 3$ is known yet: the verified solution is a two-player game. So "for every such $\phi$" is vacuously true unless one exists, and a statement must carry a `Witness` of a stock-dependent equilibrium with at least three players. The next survey should:
    *   restrict the question to $n \ge 3$;
    *   drop the suggested refutation;
    *   name that existence as a prerequisite, part of `stationary_feedback_equilibria_set`.
*   **Precise.** It is precise enough to state once the new characteristic function is defined, which "Beyond the Setup" names correctly: the Setup's `charFun` fixes outsiders at constants (`FixesOutside`).
*   **This model.** It is a near variant: the same game and a new characteristic function.
*   **Importance.** Fourth. It needs new modelling and an $n \ge 3$ equilibrium first.

## `convex_game_binding_emissions` (registered, Q8, kept)

*   **Open.** It is not answered in print, and the survey is right that the follow-ups assume interior solutions.
    *   Benchekroun and Taherkhani, read: Remark 2 infers convexity from Zaccour (2003) and [PZ03], Proposition 2, and they "focus on interior solutions". Their damages are $\pi_{i} S$, differing between players.
    *   I could not confirm the later publication in Dynamic Games and Applications 4(1) (2014) from the text I read.

    A standard argument answers it yes, and most of it is already in Lean.
*   **The lattice argument.** It is the proof of `minimax_characteristic_function_proof` (`Claims/MinimaxCharacteristicFunctionProof/Proof.lean`), with the Nash emissions in place of $\bar{e}$ outside the coalition:
    *   By `charFun_eq`, $v(K) = \text{flowCost}(K, \hat{x}_{K}) / \rho + a_{|K|} S$ in every valid game, with $\hat{x}_{K}$ = `bestEmissions K nashEmissions`.
    *   $K \cup M$ may emit $\min(\hat{x}_{K}, \hat{x}_{M})$, and $K \cap M$ may emit $\max(\hat{x}_{K}, \hat{x}_{M})$.
    *   Both agree with the Nash emissions outside their coalition, because a coalition emits no more than the Nash emissions (`optEmission_le_nash` in the proof of `irrational_behavior_proof_proof`).
    *   The emission costs match player by player.
    *   The damage terms satisfy `damage_ineq`.
    *   The singletons and $\emptyset$ fit the same formula.

    The earlier review's second-difference computation gives the same answer. I checked the argument by hand, not in Lean.
*   **What the next survey should fix.** Report Q8 as answerable by this argument, with both proofs as the route, instead of "none known" on both sides and "not checked in Lean". Its interest is now mainly as a challenge likely to be closed soon.
*   **Its bounds.** The lower bound, [PZ03], Proposition 2 for every $n$ under the interior condition, matches `findings.md` and the calibration target `convexGame`.
*   **Precise / this model.** Yes. Its sealed challenge states it on the Setup.
*   **Importance.** Last. It is registered and correct, but its novelty is low: a referee would call it a standard extension.

## On the proposals

*   **Shared closed forms.** A file that statements may import, holding `nashEmissions` and the cut-off coalition emissions, is sensible. The lemmas `charFun_eq` and `isConstantFNE_iff` would be its natural content.
*   **A characteristic function on a feedback equilibrium.** It is needed for `shapley_stock_dependent_equilibrium`. It should come with the restriction to $n \ge 3$ noted above.

## Sources I could not read

*   F. Wirl, *Dynamic voluntary provision of public goods: extension to nonlinear strategies*, European Journal of Political Economy 12 (1996) 555-560. I know it only through Jaakkola and Wagener's footnote 36.
*   E. Dockner and N. V. Long, *International pollution control: cooperative versus noncooperative strategies*, JEEM 25(1) (1993) 13-29.
*   P. Bernhard (2024) and D. Rowat (2007), cited by Jaakkola and Wagener on nonlinear MPE under constraints.
*   For Benchekroun and Taherkhani, the version in Dynamic Games and Applications; I read the 2013 working paper.

None of these changes a keep or drop decision above.

## Order

```json
[
  {"id": "stationary_feedback_equilibria_set", "verdict": "keep"},
  {"id": "constant_equilibrium_worst_feedback", "verdict": "keep"},
  {"id": "price_of_stability_feedback", "verdict": "keep"},
  {"id": "shapley_stock_dependent_equilibrium", "verdict": "keep"},
  {"id": "convex_game_binding_emissions", "verdict": "keep"}
]
```

## Merged order

Written by the survey pipeline: the order of `frontier.md` is the sum of each question's places in the survey's order and in this review's, ties by the survey's.

| Question | Survey | Review | Now |
|---|---|---|---|
| `constant_equilibrium_worst_feedback` | 1 | 2 | 1 |
| `stationary_feedback_equilibria_set` | 5 | 1 | 2 |
| `convex_game_binding_emissions` | 2 | 5 | 3 |
| `shapley_stock_dependent_equilibrium` | 3 | 4 | 4 |
| `price_of_stability_feedback` | 4 | 3 | 5 |
