# Evidence: minimax_shapley_shift

## Trust level

L1 once the audit proves `minimaxShapleyShift` (below, "Audit"). Everything else in this file is
L5 support for the statement, kept because it was the first test.

## Exact-arithmetic check of the formula

Before the proof, the formula of part 1 was checked in exact rational arithmetic on 300 random
valid games, `n = 1..5`, `ρ, δ, γ, π` random positive rationals, `ē_i` random rationals in
`[0, 12]` (many below `a`, so that bounds bind), and a random stock. Both characteristic
functions are computed from the closed forms of the proof (members emit
`max(0, ē_i - |K| a)`, outsiders `e_j^N = max(0, ē_j - a)` for `v` and `ē_j` for `v^M`), the
Shapley values from the factorial formula of `Game.shapley`, and the difference compared with
`s_i` exactly. Every player of every game matched. The script:

```python
import itertools, random
from fractions import Fraction as F
from math import factorial
def game(rho,dl,gam,pi,eb,S):
    n=len(eb); a=pi/(gam*(rho+dl))
    def opt(k,i): return max(F(0),eb[i]-k*a)
    def flow(K,x):
        k=len(K); return sum(gam/2*(x[i]-eb[i])**2 for i in K)+k*pi/(rho+dl)*sum(x)
    eN=[opt(1,j) for j in range(n)]
    def val(K,out):
        x=[opt(len(K),j) if j in K else out[j] for j in range(n)]
        return flow(K,x)/rho+len(K)*pi/(rho+dl)*S if K else F(0)
    vN=lambda K: val(K,eN); vM=lambda K: val(K,eb)
    def sh(v,i):
        return sum(F(factorial(n-len(K))*factorial(len(K)-1),factorial(n))*(v(K)-v(K-{i}))
            for r in range(1,n+1) for c in itertools.combinations(range(n),r) for K in [frozenset(c)] if i in K)
    m=[min(e,a) for e in eb]
    for i in range(n):
        pred=pi/(2*rho*(rho+dl))*(sum(m)-n*m[i])
        assert sh(vM,i)-sh(vN,i)==pred,(i,)
random.seed(3)
for t in range(300):
    n=random.randint(1,5)
    r=lambda: F(random.randint(1,9),random.randint(1,4))
    eb=[F(random.randint(0,12),random.randint(1,4)) for _ in range(n)]
    game(r(),r(),r(),r(),eb,F(random.randint(0,5)))
print("ok")
```

## Literature searches

Searched (standard and extended web search): Shapley value of the α versus γ/δ characteristic
function in linear-state pollution games; Reddy and Zaccour's δ characteristic function;
Zaccour's computation of characteristic function values for linear-state differential games;
[PZ03] with the von Neumann-Morgenstern characteristic function, asymmetric emission bounds,
corner solutions. Read: [PZ03], Section 4.2; [GMG20] (arXiv version, Sections 1 to 4 and the
appendices up to eq. (29) of the proof of Proposition 4.4). Related work, not cited by
`claim.md`: E. Marova, E. Gromova, P. Barsuk and A. Shagushina, Mathematics 8(6) (2020) 961,
https://doi.org/10.3390/math8060961 (record in `sources.json`). It computes the same four
characteristic functions with absorption, under conditions that keep controls interior, and
compares no Shapley values in the part read in round 1, about half of the text. In round 2 only
its abstract was read, so whether its remaining part compares Shapley values is unknown; it is
listed in `unverified_sources`. None of these treats [PZ03]'s model with a binding emission bound.

## Audit

`python -m loopgt audit pollution_shapley --only
LoopGT.PollutionShapley.MinimaxShapleyShift.minimaxShapleyShift`: `proved`; axioms `propext`,
`Classical.choice`, `Quot.sound`; no literature axioms. The full domain audit also reports every
calibration target `proved`.

## The proof in Lean

`Claims/MinimaxShapleyShift/Proof.lean` and `Weights.lean`, written by a Prover subagent:

*   `worstCost_eq`: for an admissible profile, the worst case for `K` is every outsider at `ē_j`
    (`IsGreatest.csSup_eq`; the flow cost increases in the outsiders' emissions because
    `|K| π/(ρ+δ) ≥ 0`).
*   `minimaxCharFun_eq_cost`, `minimaxCharFun_eq`: `v^M(K) = v(K) + |K| π/(ρ(ρ+δ)) Σ_{j∉K} m_j`,
    with the domain lemmas `charFun_eq`, `coalitionValue_eq`, `coalitionCost_best_le`.
*   `Weights.lean`: the Shapley weights of the coalitions containing `i` sum to `1`, and the
    involution `K ↦ Kᶜ ∪ {i}`, which keeps the weight, gives the Shapley value
    `(Σ_j m_j - n m_i)/2` of `K ↦ |K| Σ_{j∉K} m_j`.
*   `minimaxShapley_eq`, `minimaxIdp_eq` (`derivWithin_add_const`), `shapleyShift_eq_zero_iff`,
    `nashAbatement_const_iff`, and the witness game `n = 2`, `ρ = δ = γ = π = 1`, `ē = (0, 1)`.
