# Fair, unanimous and strategy-proof budget mechanisms for three and four projects

**Statement.** In the budget aggregation model of Bai, Xu and Li (Games and
Economic Behavior 2027), where voters dislike a division by its distance from
their ideal one in a common norm:

*   for three projects, every norm and any number of voters, some mechanism is
    strategy-proof, unanimous, anonymous and sign proportional, and satisfies
    single-minded positive share;
*   the same holds for four projects and every norm that treats the projects
    alike, such as every `l_p` norm with `p >= 1`;
*   with the `l_2` norm and any number of projects, some mechanism is
    strategy-proof, unanimous and anonymous. It is not claimed to be fair.

**Trust level.** L1: `unanimityRestoresPossibility` is proved in Lean against
the sealed Setup, with the standard axioms only.

**Audit.** `python -m loopgt audit budget_aggregation --only
LoopGT.BudgetAggregation.UnanimityRestoresPossibility.unanimityRestoresPossibility`:
`proved`; axioms `propext`, `Classical.choice`, `Quot.sound`.

**Review level.** `draft`: the claim unit is not yet sealed or frozen. The
Setup is at level `agent`.

**Why it matters.** Bai, Xu and Li prove that with a strictly convex norm, at
least three projects and two or more voters, no strategy-proof mechanism is
Pareto efficient and sign proportional, and ask for mechanisms under a weaker
efficiency condition. The claim shows that weakening it to unanimity reverses
their result for three projects, whatever the norm, and for four projects and
the usual norms. The mechanism is simple, and of a kind that Barberà, Massó and
Serizawa (1998) describe: start from a default division and move along fixed
axes only as far as all voters agree.

**What was known.** For three projects, a mechanism of this kind that is
strategy-proof, unanimous and anonymous follows at once from known results:
coordinate-wise medians along suitable axes are strategy-proof on the whole
plane, and they lie in the convex hull of their points, so the outcome is a
division (Gershkov, Moldovanu and Shi 2020; Peters, van der Stel and Storcken
1993). For any number of projects, Barberà, Massó and Serizawa (Games and
Economic Behavior 1998, Section 4) assert without proof that a rule of this
kind stays in the set of outcomes for every convex set, whatever the axes and
the default. For four projects that is false in general.

**What is new.** For three projects, a default division that makes the
mechanism sign proportional. For four projects, axes and a default for which
the outcome is a division, with a proof, and that the mechanism is fair. For
the `l_2` norm and four or more projects, axes and a default for which the
outcome is a division, with a proof.

**Limits.** The fair mechanisms are not Pareto efficient where the theorem of
Bai, Xu and Li applies, and the one for four projects responds little to
single-minded voters. For the `l_2` norm, two voters and three projects, sign
proportionality cannot be raised to proportionality, as the proof of a sealed
result of this domain shows. Fairness for five or more projects remains open.

## Review record

Written by `auto-research` from the review and the record of its run. The reasons are in [review.md](review.md).

*   Round 3: `SIGNIFICANCE: INCREMENTAL`, `VERDICT: APPROVE`.
*   Review run: `20261211T151153Z-reviewer-claude-code-b21c` (backend `claude-code`, model `claude-opus-5-5`).
*   Refutation run: `20261211T150751Z-explorer-claude-code-f015` (backend `claude-code`, model `claude-opus-5-5`): `HYPOTHESES: satisfied`, `REFUTATION: none`, in [review_refutation.md](review_refutation.md).
*   Unverified sources:
    *   H. Peters, H. van der Stel and T. Storcken, Generalized median solutions, strategy-proofness and strictly convex norms, ZOR - Methods and Models of Operations Research 38 (1993), 19-53, https://doi.org/10.1007/BF01416005
    *   H. Peters, H. van der Stel and T. Storcken, Range convexity, continuity, and strategy-proofness of voting schemes, ZOR - Methods and Models of Operations Research 38 (1993), 213-229, https://doi.org/10.1007/BF01414216
