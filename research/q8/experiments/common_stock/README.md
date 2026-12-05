# Exact enumeration of pollution cost games

From the repository root, run `python -B research/q8/experiments/common_stock/enumerate_games.py` with Python 3.10 or newer. The script uses the standard library and regenerates the three CSV files in this directory. The default Python mode enables the arithmetic assertions.

## Design and arithmetic

Set $\rho=\delta=\gamma=1$, $\pi=2$, and $S=t=0$. Then $p=\pi/(\rho+\delta)=1$ and the emission decrement is $a=p/\gamma=1$. For each $n=2,\ldots,6$, the script visits every unordered multiset of $n$ caps drawn with replacement from $\{1/2,1,3/2,2,3,4,5,6,7\}$. This yields $\binom{n+8}{n}$ profiles. Each profile has equal weight in the reported counts. The grid includes cap ties, symmetric profiles, threshold equalities, and strictly positive caps on both sides of the Nash threshold.

For each labeled coalition $K$ in a profile, let $k=|K|$. Members emit $x_i=(\bar e_i-k)_+$ and outsiders emit $x_j=(\bar e_j-1)_+$. We compute

$$
v(K)=\frac12\sum_{i\in K}(\bar e_i-x_i)^2 + k\sum_{i\in N}x_i .
$$

Representing caps and emissions in half units makes $8v(K)$ an integer. Shapley charges accumulate each marginal cost with the integer weight $k!(n-k-1)!$ for a predecessor set of size $k$. The common denominator for individual charges is $8n!$. A second calculation averages over all permutations in the four-player example. In a separate implementation check, all 242,796 coalition values agreed exactly with the rational evaluator in `research/q8/experiments/common_stock/check.py`.

## Comparisons

- For each unordered incomparable pair $K,M$, compute the slack $v(K)+v(M)-v(K\cup M)-v(K\cap M)$. Check its sign against the two stated conditions for equality. Each player in $K\mathbin{\triangle}M$ must have cap at most 1, and each player in $K\cap M$ must have cap at most $|K\cap M|$. Nested pairs automatically have zero slack and are omitted from the pair counts. Check that a profile has strictly positive slacks for all incomparable pairs exactly when at most one cap is at most 1.
- For each base $A$ and each unordered pair of distinct outsiders $i,j$, check the square formed by $A,A+i,A+j,A+i+j$. The strictness test is whether either entrant has cap above 1 or some incumbent has cap above $|A|$. These squares are already included in the incomparable-pair counts.
- Check Shapley efficiency and every nonempty proper coalition's ceiling. Each such ceiling is strict exactly when at least one player has cap above 1 on the grid.
- For each coalition, compute the interior extrapolation $v^0(k)=k\sum_i\bar e_i-k(n-k)-k^3/2$ and verify the correction

  $$
  v(K)-v^0(k)=\tfrac12\sum_{i\in K}(k-\bar e_i)_+^2 + k\sum_{j\notin K}(1-\bar e_j)_+.
  $$

  The extrapolated game gives every player $v^0(n)/n$. Check its efficiency against $v(N)$ and its proper-coalition ceilings against $v(K)$. The separate efficient equal-sharing rule gives every player $v(N)/n$. Its smallest blocker is the minimum size of a proper coalition $K$ with $|K|v(N)/n>v(K)$.

## Outputs

`by_n.csv` reports each player count and the combined totals. `by_regime.csv` partitions each row by the minimum cap $m$, using `singleton_clipping` for $m<1$, `cooperative_clipping_only` for $1\le m<n$, and `interior_admissible` for $m\ge n$. Caps equal to a threshold give feasible zero emissions at that threshold.

The 4,995 profiles contain 45 symmetric cap profiles. Of the 4,452,603 incomparable pairs, 49,462 have zero slack. Of the 836,595 squares, 20,940 have zero slack. All 714 Shapley equalities among 232,806 proper-coalition ceilings occur in the 25 profiles where every Nash emission is zero. The raw interior charges underfund the constrained total in 4,876 profiles and satisfy every proper ceiling. True Shapley charges are unequal in 4,730 profiles. Equal sharing of the true total fails in 21 profiles. The smallest blocking coalition has size one in 15 profiles, three in three profiles, four in two profiles, and five in one profile. All counts describe this finite grid.

`witness.csv` gives the full coalition ledger for caps $(1/2,1/2,1,3/2)$, labeling players from one in that order. Each slack is the coalition's value minus its assigned charge. The true cost is $15/8$ and the equal charge is $15/32$. The only blocking coalition under equal division is $\{1,2,4\}$, whose costs fall from $45/32$ to $11/8$ upon deviation. Its Shapley charge is $107/96$, leaving slack $25/96$. The individual Shapley charges are $(37/96,37/96,73/96,11/32)$.
