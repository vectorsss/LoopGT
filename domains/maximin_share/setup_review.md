# Setup review: maximin_share

The Setup is frozen only after a human has ticked every box. Lean guarantees
that a proof matches the Setup. Only this review guarantees that the Setup
matches the intended model.

Source: the owner's statement of the question `mms_three_agents_goods`, "The
maximin share guarantee for three agents with goods", cited below as [S] and
quoted in full in the next section. It is not a paper. Its definitions hold
where the literature differs. The literature, for calibration alone:

*   [FST21]: U. Feige, A. Sapir and L. Tauber, *A tight negative example for
    MMS fair allocations*, WINE 2021,
    https://doi.org/10.1007/978-3-030-94676-0_20, read as
    https://arxiv.org/abs/2104.04977v2;
*   [FN22]: U. Feige and A. Norkin, *Improved maximin fair allocation of
    indivisible items to three agents*, 2022,
    https://arxiv.org/abs/2205.05363v1.

## The source

[S], its sections "Question", "Definitions" and "Answered when":

> What is the largest $r$ such that every instance with three agents with
> additive valuations over indivisible goods has an $r$-MMS allocation?
>
> An instance has a finite set $M$ of items and $n$ agents; here $n = 3$.
> Agent $i$ has a valuation $v_i$ that gives every item a real value
> $v_i(j) \ge 0$, and the value of a set of items is the sum of the values of
> its items (additive valuations, goods).
>
> An allocation is a partition of $M$ into $n$ bundles $A_1, \dots, A_n$, one
> for each agent; every item is given to exactly one agent, and a bundle may
> be empty.
>
> The maximin share of agent $i$ is the largest value that she can secure by
> splitting $M$ into $n$ bundles and receiving a bundle of least value:
> $\mathrm{MMS}_i = \max \min_{k} v_i(B_k)$, where the maximum is over the
> partitions $B_1, \dots, B_n$ of $M$ into $n$ bundles.
>
> For a real $r$, an allocation is $r$-MMS if $v_i(A_i) \ge r \cdot
> \mathrm{MMS}_i$ for every agent $i$. The quantity asked for is the largest
> $r$ such that every instance with three agents, with any finite number of
> items, has an $r$-MMS allocation. A lower bound $\ell$ on it says that every
> such instance has an $\ell$-MMS allocation. An upper bound $u$ on it is
> shown by one instance that has no $r$-MMS allocation for any $r > u$.
>
> [Answered when:] A lower bound above $11/12$, or an upper bound below
> $39/40$. The exact value answers it in full.

## Degenerate instances

| Excluded instance | Source passage | Excluded by | Status |
|---|---|---|---|
| no agents, or any number of agents but three | [S]: "$n$ agents; here $n = 3$" | the type `Instance 3` of the instances of `family` | [ ] |
| a negative value $v_i(j) < 0$ (a chore) | [S]: "a real value $v_i(j) \ge 0$" | `Instance.Valid.value_nonneg` | [ ] |
| a player without strategies | does not arise: the model has no strategies. Every instance has an allocation, since $n = 3 > 0$ | nothing to exclude | [ ] |

Not excluded, because the model of [S] has them, and harmless, because every
maximin share, or the one concerned, is $0$ and the condition
$v_i(A_i) \ge r \cdot 0$ always holds:

*   no items or fewer than three ([S]: "any finite number of items"): every
    maximin share is $0$, so every allocation is $r$-MMS for every $r$;
*   an agent who values every item $0$, or whose maximin share is $0$ for
    another reason ([S]: $v_i(j) \ge 0$).

Such an instance has no gap above any $\delta \ge 0$, so it cannot witness an
upper bound on the quantity below $1$. In the first case it has no gap above
any $\delta$ at all. In the second a $1$-MMS allocation exists: one of the
other two agents cuts the items into her three maximin bundles, the other
takes the bundle she values most, which is worth at least a third of all the
items to her and so at least her maximin share (`Stmt_mmsLeProportional`), the
first takes one of the two that are left, and the agent whose share is $0$ the
last. A gap above a negative $\delta$ is possible there: with three items that
two agents value $1$ each and the third agent $0$, no allocation is
$3/2$-MMS.

## Definitions

| Item | Source | Status | Notes |
|---|---|---|---|
| `Instance n`: `numItems`, `value : Fin n → Fin numItems → ℝ` | [S]: "a finite set $M$ of items and $n$ agents", "a real value $v_i(j)$" | [ ] | agents `0, ..., n-1` for the source's `1, ..., n`; `M = Fin numItems` |
| `Instance.Valid` | [S]: $v_i(j) \ge 0$ | [ ] | one field, nothing else |
| `Instance.Partition`: `Fin numItems → Fin n` | [S]: "a partition of $M$ into $n$ bundles ... every item is given to exactly one agent, and a bundle may be empty" | [ ] | the map from an item to its bundle. One type for the allocation `A` and for the partition `B` of the maximin share |
| `Instance.bundle I B k` | [S]: $A_k$, $B_k$ | [ ] | `{j : B j = k}` |
| `Instance.bundleValue I i S` | [S]: "the value of a set of items is the sum of the values of its items" | [ ] | `∑_{j ∈ S} v_i(j)` |
| `Instance.mms I i` | [S]: $\mathrm{MMS}_i = \max \min_k v_i(B_k)$ | [ ] | `⨆ B, ⨅ k, v_i(B_k)`, in agent `i`'s own valuation; finite and nonempty index types, so a maximum and a minimum (`Stmt_mmsIsGreatest`) |
| `Instance.IsMMSAllocation I r A` | [S]: $v_i(A_i) \ge r \cdot \mathrm{MMS}_i$ for every $i$ | [ ] | weak inequality; `r` any real; agent `i` receives the bundle `i` |
| `Instance.HasMMSAllocation I r` | [S]: "has an $r$-MMS allocation" | [ ] | `∃ A` |
| `family` | [S]: "every instance with three agents" | [ ] | `Inst := Instance 3`, `valid := Instance.Valid` |
| `exceedsGap I δ` | [S]: the quantity, through $\delta = 1 - r$ ([FST21], Section 1.1 and Section 7) | [ ] | `¬ HasMMSAllocation (1 - δ)`; see "The quantity" |

### The quantity

The quantity of [S] is $\rho = \sup \{r \in \mathbb{R} : \text{every instance
has an } r\text{-MMS allocation}\}$. The supremum is attained, since an
instance has finitely many allocations, so $\rho$ is the largest such $r$, as
[S] says. It is a worst case over the instances, but a smallest value. The worst
cases of `lean/LoopGT/Core.lean` are largest values, and its relation
`exceeds i b` must get weaker as `b` decreases. So the Setup states the gap
$1 - \rho$, which [FST21] calls $\mathrm{Gap}$ and $\delta_3$. The two sides of
the question change places:

| [S] | In the Setup's terms |
|---|---|
| $\ell$ is a lower bound: every instance has an $\ell$-MMS allocation | `NeverExceeds family (fun _ => True) exceedsGap (1 - ℓ)`, an upper bound on the gap |
| $u$ is an upper bound | `ExceedsInLimit family (fun _ => True) exceedsGap (1 - u)`, a lower bound on the gap |
| a lower bound above $11/12$ | an upper bound on the gap below $1/12$ |
| an upper bound below $39/40$ | a lower bound on the gap above $1/40$ |

`NeverExceeds` at $1 - \ell$ unfolds to "every valid instance has an
$\ell$-MMS allocation", word for word. `ExceedsInLimit` at $1 - u$ unfolds to
"for every $r > u$ some valid instance has no $r$-MMS allocation", that is
$\rho \le u$. [S] shows an upper bound by one instance that serves every
$r > u$, which implies it.

## Statements

Every `Holds` is paired with a `Witness` for the same condition (`AGENTS.md`,
rule 2).

| Item | Source | Status | Notes |
|---|---|---|---|
| `Stmt_nonempty`: `Witness family (fun _ => True)` | non-emptiness target | [ ] | e.g. no item, or the instance of `Stmt_nineItems` |
| `Stmt_mmsIsGreatest`: `MMS_i` is the greatest `x` for which some partition has three bundles worth at least `x` | [S], the definition in words; [FN22], Definition 1; [FST21], Definition 6 | [ ] | a supremum or an infimum that is not attained, or over an empty set, would fail it |
| `Stmt_mmsLeProportional`: `MMS_i ≤ v_i(M) / 3` | [FN22], Proposition 7 | [ ] | the part about goods, for $n = 3$ |
| `Stmt_fewItems`: fewer than three items give `MMS_i = 0`, and an `r`-MMS allocation for every `r` | small instances; [FN22], Section 1, "fewer goods than agents" | [ ] | fails if the proportional share stands in place of `MMS_i`, or if a bundle must not be empty |
| `Stmt_allButOneSame`: a `1`-MMS allocation exists if all agents but one have the same valuation | [FST21], Proposition 7 | [ ] | for $n = 3$; "all agents" is the case in which the agent `a` has it too |
| `Stmt_nineItems`: an instance with nine items, every `MMS_i = 40`, a `39/40`-MMS allocation and no `r`-MMS allocation for `r > 39/40` | [FST21], Theorem 1 and Section 2 | [ ] | that the instance has a `39/40`-MMS allocation follows from [FST21], Theorem 3, and was checked for this instance by brute force |
| `Stmt_nineItemsGap`: `ExceedsInLimit (numItems = 9) exceedsGap (1/40)` | [FST21], Theorem 1, "$\mathrm{Gap}(n = 3, m = 9) \ge 1/40$" | [ ] | the same fact through `exceedsGap` |
| `Stmt_exceedsGapMonotone`: on valid instances `exceedsGap I δ` and `δ' ≤ δ` give `exceedsGap I δ'` | `lean/LoopGT/Core.lean`, "Worst cases over a family" | [ ] | needs `v_i(j) ≥ 0` |

The instance of [FST21], Section 2, for `Stmt_nineItems`, items $e_1, \dots,
e_9$ in order:

| Agent | $e_1$ | $e_2$ | $e_3$ | $e_4$ | $e_5$ | $e_6$ | $e_7$ | $e_8$ | $e_9$ | An MMS partition |
|---|---|---|---|---|---|---|---|---|---|---|
| R | 1 | 16 | 23 | 26 | 4 | 10 | 12 | 19 | 9 | the rows $e_1 e_2 e_3$, $e_4 e_5 e_6$, $e_7 e_8 e_9$ |
| C | 1 | 16 | 22 | 26 | 4 | 9 | 13 | 20 | 9 | the columns $e_1 e_4 e_7$, $e_2 e_5 e_8$, $e_3 e_6 e_9$ |
| U | 1 | 15 | 23 | 25 | 4 | 10 | 13 | 20 | 9 | $e_2 e_4$, $e_3 e_5 e_7$, $e_1 e_6 e_8 e_9$ |

A brute force over all $3^9$ partitions in the Modeler's run gives the maximin
shares $40, 40, 40$ and $39/40$ as the largest $r$.

Not a target: the literature's lower bound, an $11/12$-MMS allocation for every
instance ([FN22], Theorem 12, which follows from Theorem 14). Its proof is the
output of a solver of mixed integer programs, so no Prover could be expected to
close it. Nor is [FST21], Theorem 3, whose proof is computer assisted too.

## Differences from the literature

The report on the literature found that every definition of [S] agrees with the
standard one, and so did the Modeler's reading of [FST21] and [FN22]. Where the
wording differs, the Setup follows [S]:

*   **An agent whose maximin share is $0$.** In [S] the condition
    $v_i(A_i) \ge r \cdot \mathrm{MMS}_i$ then always holds. [FST21] defines
    the gap by an agent who "gets at most a $1 - \delta$ fraction of her MMS",
    which such an agent does, read literally, whenever she gets nothing; [FN22],
    Section 3.1, assumes positive maximin shares without loss of generality.
*   **The range of $r$.** [S] takes any real $r$; [FN22], Definition 3, takes
    $\rho > 0$. For $r \le 0$ every allocation is $r$-MMS.
*   **Empty bundles.** [S] allows them in words; the papers leave it implicit.
*   **The proportional share is not the maximin share.** With $v_i(M)/3$ in
    place of $\mathrm{MMS}_i$ for one prespecified agent the answer is exactly
    $11/12$ ([FN22], Theorem 12 and Proposition 13). The Setup uses
    $\mathrm{MMS}_i$ for all three agents.

## Open choices made by the Modeler

*   **The number of agents is a parameter of the type `Instance`, and `family`
    sets it to three.** [S] defines its terms for $n$ agents and then says "here
    $n = 3$". Every statement is about `family`, so about three agents.
*   **The gap in place of $r$** ("The quantity"): the only change of form. It
    adds no hypothesis.
*   **Real values**, as in [S]. The report notes that rational values would give
    the same answer.
*   **Items and agents are numbered from `0`**, as `Fin numItems` and `Fin 3`.
    No definition depends on the order.
*   **No notion beyond the question's**: no proportional share, no ordered
    instances, no chores, no algorithm. `Stmt_mmsLeProportional` writes
    `v_i(M) / 3` out.

## Formulas that could not be read cleanly from the source

None in [S]. In the text extracted from the two PDFs the stacked fractions are
broken; $39/40$, $1/40$ and $11/12$ were read with the help of the surrounding
text, and they agree with [S] and with the brute force above.

Reviewer: ____  Date: ____
