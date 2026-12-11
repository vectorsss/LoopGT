Written by an agent, not reviewed by a human.

# Review of the open questions on `budget_aggregation`

The file lists 14 questions. `domains/budget_aggregation/questions.json` does
not exist, so all 14 are new. There are no results and no claims on this
domain. I keep 12 and drop 2: `core_fair_share_l2`, which published
theorems answer, and `pareto_gap_l2`, which a one-line mechanism answers.

**What I read.** The arXiv versions, at the theorems and questions that the
survey cites: [BBGPSS26] 2608.01228, [BGSS25] 2402.15904v3, [FPPV21]
1905.00457v2, [BFSU24] 2405.20303v2, [CCP24] 2203.09971v1, Freeman and
Schmidt-Kraepelin 2309.02613v2, and Jia 2609.19394v2 (its statements; I did
not check its proofs). Unless a section says otherwise, the survey's citations
of these texts are right.

**What I could not read.** [BXL27] itself: its DOI gave only a redirect page.
Its theorems I know from the sealed Setup and `calibration.md`; what the
survey quotes from its Section 5 is unchecked. Peters, van der Stel and
Storcken 1992, and van der Stel 2000: the publishers refused, and I saw only an
abstract of the second one's working paper and a search engine's summary of
its review. So I cannot exclude that van der Stel's "partial results and
conjectures" bear on dimension three. No search found a text that treats
convex subsets of Euclidean space, such as the simplex, with Euclidean
preferences and strategy-proofness for single voters.

"Computed" below means a random search in floating point that I ran once
(40,000 profiles with at most 5 voters, one random misreport each). It is
evidence, not a proof.

## `anonymous_efficient_three_projects`

Keep. Open as far as I found, and precise. On the whole plane it is a theorem
(quoted by Jia, Section 1). I found no version for the triangle.

The "if" direction holds on the triangle: for odd n the coordinate-wise median
of points in the plane lies in their convex hull, so it stays in the simplex,
and with the l2 norm the efficient divisions are that hull ([BBGPSS26],
Proposition 5.1). So the question is only whether there are others. It mostly
transfers a known theorem to a bounded domain, hence the low rank.

## `core_fair_share_l2`

**Drop: answered, in the negative, for every n >= 2 and m >= 3.** [BGSS25],
Section 8, do ask it, but later theorems settle it. With the l2 norm, core fair
share implies both conditions of a known impossibility:

*   *Pareto efficiency.* With S = N the definition says that no q' is strictly
    better for every voter. If q' is weakly better for all and q' is not q,
    then by strict convexity the midpoint of q and q' is strictly better for
    all. So the outcome is efficient.
*   *Single-minded positive share.* Let p_i = e_j and let q be a worst division
    for i, so d(p_i, q) = sqrt(2). With S = {i} and q' = e_j, every q'' gives
    ||e_j - (1/n) e_j - (1 - 1/n) q''|| = (1 - 1/n) ||e_j - q''||
    <= (1 - 1/n) sqrt(2) < sqrt(2). So {i} blocks q.

No mechanism is strategy-proof and efficient with single-minded positive share:
[BBGPSS26], Theorem 5.3(a), for l2, n >= 2, m >= 3; also [BXL27], Corollary 5,
which the calibration proves in Lean (`lpPositiveShareImpossibility`). The
argument works for every strictly convex norm. [BGSS25], Remark 4, is no
obstacle: it concerns proportionality, which is not needed. For l1 and l-infinity
core fair share implies proportionality ([BGSS25], Proposition 4).

## `efficient_strategyproof_dictatorship`

Keep. Open as far as I found, and precise on the Setup as it stands. The
bounds are right: [BBGPSS26], Lemma 5.2 and Theorem 5.3(b), say what the
survey says, and the calibration has the two-block lemma for strictly convex
norms (`StrategyProof.block_dictatorship_of_paretoEfficient`).

The condition m >= 4 is needed: for m = 3 and odd n the coordinate-wise median
is a counterexample on the simplex itself, not only on the plane (see
`anonymous_efficient_three_projects`). The survey says only the latter. It is
the natural completion of Theorem 5.3(b) and would turn an impossibility with
fairness into one without.

## `every_norm_proportional`

Keep. Open as far as I found, and precise on the Setup. [BGSS25], Section 8,
ask to "pinpoint domain conditions that cause impossibilities", which is
weaker than what the survey's words suggest, but the question stands by itself.
A counterexample norm would be as informative as a proof.

## `individual_fair_share_l1`

Keep. Open and precise: [BBGPSS26], Propositions 4.4 and 4.5, Corollary 3.12
and Theorem 4.7 are as cited, and the bound 2 - 2/n is the overlap 1/n. Their
Section 6 does not pose this question; it only recommends to explore
phantoms that depend on the profile. The survey does not claim otherwise.

## `mean_distance_l1_four_projects`

Keep. Open: the gaps 1/2 to 1, and 3/4 to 1 for anonymous, neutral and
continuous mechanisms, are as cited. One repair for the next survey: "the
least r" may not be attained, so ask for the infimum. It asks for a constant
in one case, so it ranks below the question for all m.

## `mean_distance_l1_many_projects`

Keep. Open: [CCP24], Section 5, call it "the most interesting open question",
and no later paper that I found answers it, Cembrano, Freeman, Schmidt-Kraepelin
and Utke (arXiv:2602.23027; text searched, not read in full) included. The
bounds are right. The authors do not ask for anonymity, neutrality or
continuity, and neither does the survey.

## `pareto_gap_l2`

**Drop: a standard argument answers it, in the affirmative.** Take any
eps < 1/3 and let A(P) be the point of the smaller simplex
K = {q : q_j >= eps for all j} that is closest to the ideal division of voter 1.

*   Strategy-proof: only voter 1 matters, and she gets the best point of K.
*   Sign proportional: every share is at least eps > 0.
*   g(A) <= 3 eps: (1 - 3 eps) p_1 + eps (1, 1, 1) is in K, within
    3 eps ||p_1 - (1/3, 1/3, 1/3)|| < 3 eps of p_1. Voter 1's disutility is
    below 3 eps, so no common improvement reaches that.

So the infimum of g(A) is 0 for every single n, and its limit is 0. The
impossibility ([BXL27], Theorem 1) says only that it is not attained.

Adding anonymity is not enough to repair it: for odd n, the coordinate-wise
median (one axis along an edge) with (n-1)/2 phantoms just inside each end of
both coordinate ranges is anonymous, strategy-proof and, as computed for
n = 3, 5, sign proportional and within O(eps) of the median, which is
efficient. A next survey could fix the size of the minority shares, or ask for
even n with anonymity.

## `proportional_unanimous_l2`

Keep. Open as far as I found, and precise on the Setup. [FPPV21], Section 7, do
ask for strategy-proof mechanisms for l2. [BGSS25], Remark 4, is as cited.

## `sign_proportional_linf`

Keep. Open for m >= 4 as far as I found, and the reduction for m = 3 is right.
The conjecture in [BGSS25], Section 5.2, is as quoted. It is not immediate from
[BBGPSS26], Theorem 4.3: with l-infinity an efficient division may fund a
project that nobody wants ([BGSS25], Section 5.2). Still, [BGSS25], Appendix D,
handles that for Theorem 2, so the answer may be a routine extension, and the
l-infinity norm is little used: a low rank.

## `sign_proportional_unanimous`

Keep, with a remark. Precise. No source found answers it, but part of it
has an elementary answer that the survey misses. With the l2 norm and m = 3 or
m = 4, for every n, such a mechanism exists: in a suitable orthonormal basis,
take in each coordinate the median of the n reports and n - 1 phantoms at the
uniform division. It is strategy-proof and unanimous as a coordinate-wise
generalised median. The basis: for m = 3 one axis along an edge; for m = 4 two
axes along two opposite edges. Each facet's normal then has at most two
nonzero coordinates, and such a half-space is closed under coordinate-wise
medians, so the outcome stays in the simplex. Computed for n <= 5: no exit, no
manipulation found, and at every single-minded profile each supported project
gets at least 1/m.

So what is left is l2 with m >= 5, where the basis argument breaks, and other
strictly convex norms. Asked for all norms at once, one bad norm refutes it;
the next survey should consider l2 with m >= 5 as a question of its own.

## `strategyproof_unanimous_continuous`

Keep. Open as far as I found, and precise. Jia's Theorem 7.1 is as cited, and
its proof lets voters report any point of R^d, so it does not cover the simplex
as it stands. The planar case is older (Peters, van der Stel and Storcken 1993,
Theorem 5, as quoted by Jia); the survey could cite it. A proof would be the
first step of most structural results here.

## `unanimous_non_phantom_l1`

Keep. Open: [BFSU24], Section 4, pose it and say "we do not have a complete
answer", and they expect their proof to extend to larger n but not to larger m.
Theorems 4 and 5 and [FPPV21], Theorem 4.8, are as cited. Precise, with the
definitions it names.

## `voter_specific_norms`

Keep. Open as far as I found, and a near variant (players that differ). Precise.
The proof for a common norm does not carry over as it is: with different norms
the efficient set of two voters is a curve, not the segment, and voters with the
same ideal division no longer form a block with one preference. I expect n = 2
to follow by the same method, so the content is in n >= 3. No paper asks it, and
it only widens a theorem's hypotheses, hence the last rank.

## Order

```json
[
  {"id": "mean_distance_l1_many_projects", "verdict": "keep"},
  {"id": "efficient_strategyproof_dictatorship", "verdict": "keep"},
  {"id": "proportional_unanimous_l2", "verdict": "keep"},
  {"id": "unanimous_non_phantom_l1", "verdict": "keep"},
  {"id": "every_norm_proportional", "verdict": "keep"},
  {"id": "strategyproof_unanimous_continuous", "verdict": "keep"},
  {"id": "individual_fair_share_l1", "verdict": "keep"},
  {"id": "sign_proportional_unanimous", "verdict": "keep"},
  {"id": "mean_distance_l1_four_projects", "verdict": "keep"},
  {"id": "anonymous_efficient_three_projects", "verdict": "keep"},
  {"id": "sign_proportional_linf", "verdict": "keep"},
  {"id": "voter_specific_norms", "verdict": "keep"},
  {"id": "core_fair_share_l2", "verdict": "drop", "reason": "Answered in the negative: with a strictly convex norm core fair share implies Pareto efficiency and single-minded positive share, which no strategy-proof mechanism combines for n >= 2 and m >= 3 (Bei et al., arXiv:2608.01228, Theorem 5.3(a); Bai, Xu and Li, GEB 2027, Corollary 5)."},
  {"id": "pareto_gap_l2", "verdict": "drop", "reason": "A standard argument answers it affirmatively: the point closest to one fixed voter's ideal division among the divisions with all shares at least eps is strategy-proof and sign proportional with g(A) < 3 eps, so the infimum is 0 for every n."}
]
```

## Merged order

Written by the survey pipeline: the order of `frontier.md` is the sum of each question's places in the survey's order and in this review's, ties by the survey's.

| Question | Survey | Review | Now |
|---|---|---|---|
| `efficient_strategyproof_dictatorship` | 1 | 2 | 1 |
| `proportional_unanimous_l2` | 2 | 3 | 2 |
| `mean_distance_l1_many_projects` | 5 | 1 | 3 |
| `every_norm_proportional` | 3 | 5 | 4 |
| `sign_proportional_unanimous` | 4 | 8 | 5 |
| `individual_fair_share_l1` | 7 | 7 | 6 |
| `strategyproof_unanimous_continuous` | 11 | 6 | 7 |
| `unanimous_non_phantom_l1` | 14 | 4 | 8 |
| `mean_distance_l1_four_projects` | 10 | 9 | 9 |
| `voter_specific_norms` | 8 | 12 | 10 |
| `sign_proportional_linf` | 9 | 11 | 11 |
| `anonymous_efficient_three_projects` | 12 | 10 | 12 |

Dropped, and not numbered:

*   `core_fair_share_l2`: Answered in the negative: with a strictly convex norm core fair share implies Pareto efficiency and single-minded positive share, which no strategy-proof mechanism combines for n >= 2 and m >= 3 (Bei et al., arXiv:2608.01228, Theorem 5.3(a); Bai, Xu and Li, GEB 2027, Corollary 5).
*   `pareto_gap_l2`: A standard argument answers it affirmatively: the point closest to one fixed voter's ideal division among the divisions with all shares at least eps is strategy-proof and sign proportional with g(A) < 3 eps, so the infimum is 0 for every n.
