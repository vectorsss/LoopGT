Written by agents, not reviewed.

# Open questions on `maximin_share`

## The maximin share guarantee for three agents with goods

*   **Id.** `mms_three_agents_goods`
*   **Question.** What is the largest $r$ such that every instance with three agents with
    additive valuations over indivisible goods has an $r$-MMS allocation?

    Answered when:

    A lower bound above $11/12$, or an upper bound below $39/40$. The exact
    value answers it in full.

    Definitions, as the owner gives them:

    An instance has a finite set $M$ of items and $n$ agents; here $n = 3$.
    Agent $i$ has a valuation $v_i$ that gives every item a real value
    $v_i(j) \ge 0$, and the value of a set of items is the sum of the values of
    its items (additive valuations, goods).

    An allocation is a partition of $M$ into $n$ bundles $A_1, \dots, A_n$, one
    for each agent; every item is given to exactly one agent, and a bundle may
    be empty.

    The maximin share of agent $i$ is the largest value that she can secure by
    splitting $M$ into $n$ bundles and receiving a bundle of least value:
    $\mathrm{MMS}_i = \max \min_{k} v_i(B_k)$, where the maximum is over the
    partitions $B_1, \dots, B_n$ of $M$ into $n$ bundles.

    For a real $r$, an allocation is $r$-MMS if $v_i(A_i) \ge r \cdot
    \mathrm{MMS}_i$ for every agent $i$. The quantity asked for is the largest
    $r$ such that every instance with three agents, with any finite number of
    items, has an $r$-MMS allocation. A lower bound $\ell$ on it says that every
    such instance has an $\ell$-MMS allocation. An upper bound $u$ on it is
    shown by one instance that has no $r$-MMS allocation for any $r > u$.

    References, as the owner gives them:

    *   U. Feige and A. Norkin, *Improved maximin fair allocation of indivisible
        items to three agents*, arXiv:2205.05363: every instance with three
        agents has an $11/12$-MMS allocation. The same paper shows that the
        worst case is attained with at most 27 items, so the quantity is a
        rational number and the value of a finite program.
    *   U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair
        allocations*, WINE 2021, arXiv:2104.04977: an instance with three agents
        and nine items that has no $r$-MMS allocation for $r > 39/40$, and a
        proof that no instance with nine items is worse.

    Asked by the owner in a statement file; no survey listed this question.
*   **Lower bound.** $11/12$: every instance with three agents has an $11/12$-MMS allocation. Uriel Feige, Alexey Norkin, "Improved maximin fair allocation of indivisible items to three agents", arXiv:2205.05363v1, 2022, Theorem 12 (it follows from Theorem 14, proved in Section 3.4). Read, except the code in the appendices. The proof is computer assisted: the value is the output of an online solver on a mixed integer program, which was not rerun here, and the search found no version of the paper in a journal or proceedings.
*   **Upper bound.** $39/40$: an instance with three agents and nine items has no $r$-MMS allocation for any $r > 39/40$. Uriel Feige, Ariel Sapir, Laliv Tauber, "A tight negative example for MMS fair allocations", WINE 2021, pp. 355-372, DOI 10.1007/978-3-030-94676-0_20, arXiv:2104.04977v2, Theorem 1 (proved by hand in Section 2). Read in the arXiv version; a brute force over all $3^9$ allocations in this run confirms that every agent's maximin share is $40$ and that the best allocation gives some agent only $39$.
*   **Our claims.** none
*   **Beyond the Setup.** Not assessed: the question comes from a statement file, and its challenge says what it adds to the Setup.

## Proposals

None.
