# Exact enumeration of four-source exposure networks

Run the following command from this directory with Python 3.10 or newer. The implementation uses the standard library. It checks the full design and regenerates four CSV files beside the script. Use `--output DIRECTORY` to write another copy.

~~~text
python -B enumerate_networks.py
~~~

## Design and units

Each of four labelled players both emits and receives pollution. The entry $w_{ij}$ gives the discounted marginal damage to receiver $i$ from source $j$. The discount rate and each quadratic abatement coefficient equal one, and all initial loads are zero. Every diagonal weight equals one. The 12 ordered off-diagonal entries independently take values zero and one half. Each source's cap independently takes the value one half or three halves. Its Nash emission is zero or one half, respectively. The design contains $2^{12}2^4=65{,}536$ labelled games. Graphs related by a relabelling occur separately.

In the integer graph mask, the least significant bit denotes the arc from 1 to 2. Subsequent bits proceed by increasing source, then increasing receiver, skipping the diagonal. Coalition and activity masks put player 1 in the least significant bit. The physical graph retains every positive off-diagonal arc. The active graph retains only arcs whose source emits at Nash. Every player remains a vertex. Connectivity and completeness refer to the underlying undirected graph.

For a coalition $A$, let $p_{Aj}=\sum_{i\in A}w_{ij}$. Members emit $e_j=\max(0,\bar e_j-p_{Aj})$ and outsiders emit $e_j=\max(0,\bar e_j-1)$. The program computes the original minimized cost

$$
v(A)=\sum_{j\in A}\tfrac12(\bar e_j-e_j)^2+\sum_{j=1}^4 p_{Aj}e_j .
$$

Caps, emissions and pressures are represented as integers after multiplication by two. A member's abatement cost in eighths is the square of the doubled abatement. Source damage in eighths is twice the product of doubled pressure and doubled emissions. Summing the marginal cost vectors of all 24 player orders gives Shapley costs in units of $1/192$.

## Checks and outputs

- **Individual constraints.** For every one of the 14 nonempty proper coalitions $A$, compare $v(A)-\phi(A)$ with zero. The checker independently asks whether any active-source arc crosses the cut in either direction. Across all games there are 184,416 tight constraints and 733,088 strict constraints. The two sides of a cut each count as one coalition constraint.
- **Dimension.** The script forms differences of the 24 marginal vectors from the first vector, drops the last coordinate by efficiency and calculates affine rank by exact integer row reduction. It compares this direct rank with four minus the number of weak components of the active graph. The core dimensions 0, 1, 2 and 3 occur in 6,561, 9,234, 18,579 and 31,162 games. All proper constraints are strict exactly when the active graph is connected.
- **Incomparable pairs.** For each of the 55 unordered incomparable pairs, form $v(K)+v(M)-v(K\cup M)-v(K\cap M)$. Write $I=K\cap M$, $L=K\setminus M$ and $R=M\setminus K$. An exclusive witness is an active source in $L$ with a positive arc into $R$, or vice versa. A shared witness is a source $j\in I$ with positive exposure to both $L$ and $R$ and with $\bar e_j>p_{Ij}$. The direct slack is positive exactly when at least one witness exists. Only the exclusive mechanism applies in 1,915,120 cases, only the shared mechanism in 133,920, and both in 159,456. The other 1,395,984 pairs have zero slack. Direct all-pairs strictness coincides with active completeness in all 65,536 games. Exactly 864 of the three-active and 729 of the four-active games satisfy it.
- **Lower bounds.** The isolated benefit of one active arc is $H(1/2,1/2)=1/8$, where $H(w,r)=\int_0^w\min(u,r)\,du$. Hence the arc bound is $1/16$ per directed active arc crossing the cut. It equals the direct Shapley margin on 150,912 cuts with a positive bound and 184,416 with zero bound. On the remaining 582,176 cuts, the direct margin is larger. The maximum difference is one half. For example, in the complete directed graph with every source active, a two-player coalition has margin one and arc bound one half. The checker also evaluates $[v(A)+v(A^c)-v(N)]/\binom{4}{|A|}$ independently. On this grid the arc bound is larger on 614,504 cuts and equal on 303,000.

| File | Contents |
| --- | --- |
| [by_activity.csv](by_activity.csv) | Game counts, physical and active connectivity, strict and tight Shapley constraints, pair mechanisms, rank checks and games with every pair strict, grouped by number of active sources |
| [bounds.csv](bounds.csv) | Counts of zero equality, positive equality and strict inequality for the arc bound, largest margin minus bound, and comparison with the complementary bound |
| [dimensions.csv](dimensions.csv) | Distribution of directly computed affine ranks for each active-source count |
| [examples.csv](examples.csv) | Coalition costs, Shapley sums, margins and arc bounds for every coalition of the chain and augmented-chain games |

## Worked cases

Only player 1 emits at Nash in the physical chain $1\to2\to3\to4$. The active graph has the single arc $1\to2$. The Shapley vector is $(15/16,5/16,1/8,1/8)$, and the direct rank is one. Coalition $\{1,2\}$ pays its stand-alone cost of $5/4$. Coalition $\{1\}$ receives a margin of $1/16$, exactly one half of the isolated benefit. Adding physical arcs $1\to3$ and $1\to4$ connects the active graph while preserving the Nash emissions and grand-coalition cost of $3/2$. The new vector is $(23/32,25/96,25/96,25/96)$, rank is three and the smallest proper-coalition margin is $11/96$.

The shared-source threshold also admits a four-player comparison. Retain player 1 as the sole active source. Use only the arcs $1\to3$ and $1\to4$, and take $K=\{1,2,3\}$ and $M=\{1,2,4\}$. The four costs for $K,M,K\cup M,K\cap M$ are $11/8,11/8,3/2,9/8$, giving slack $1/8$. Adding $1\to2$ brings the intersection pressure to $3/2$. The intersection cost rises to $5/4$ and the pair becomes tight.

## Figure reproduction

From the repository root, run `python -B research/q8/experiments/network/chain_figure.py` after the enumeration. It reads `examples.csv` and writes `chain-figure.pdf`. The figure uses the same node positions for both networks, solid arrows for active-source links, and dashed arrows for inactive-source links.
