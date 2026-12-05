# Evidence: price_of_anarchy

## Trust level

L1: the audit proves `priceOfAnarchy` against the sealed Setup (below, "Audit"). The check below
is L5 support, kept because it was the first test of the formula.

## Exact-arithmetic check

Before the proof, the per-player formulas and the bound were checked in exact rational
arithmetic on 20000 random valid games, `n = 1..6`, `x_i = ē_i / a` random in `[0, 2n]` (so
that bounds bind in many games), and a random stock (zero in two thirds of the games). On 200
of them, with random positive rational `ρ, δ, γ, π`, the normalised totals were compared with
the totals computed from the cost of constant emissions,
`Σ_i γ/(2ρ) (ē_i - e_i)² + n (π S/(ρ+δ) + π Σ_j e_j / (ρ (ρ+δ)))`, with
`e_i^N = max(0, ē_i - a)` and `e_i^I = max(0, ē_i - n a)`. Every game satisfied the bound
`r_n`; the largest ratios found and the exact values at the claimed worst games:

| n | largest random ratio | ratio at `x_i = 2 - 1/n`, `s = 0` | `r_n` | ratio at `x_i = n`, `s = 0` | `q_n` |
|---|---|---|---|---|---|
| 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 1.3333 | 4/3 | 4/3 | 5/4 | 5/4 |
| 3 | 1.7851 | 9/5 | 9/5 | 13/9 | 13/9 |
| 4 | 2.2157 | 16/7 | 16/7 | 25/16 | 25/16 |
| 5 | 2.6163 | 25/9 | 25/9 | 41/25 | 41/25 |
| 6 | 2.5918 | 36/11 | 36/11 | 61/36 | 61/36 |

Cheapest test that could have killed it: `n = 2`, `x = (3/2, 3/2)`, `s = 0`. Nash total
`2 · (2 · 1/2 + 1/2) = 3`, cooperative `2 · 9/8 = 9/4`, ratio `4/3 = r_2`.

The script:

```python
# Exact check of the price of anarchy formula of the Petrosjan-Zaccour game.
# Units: a = pi/(gamma(rho+delta)), x_i = ebar_i/a, s = rho*S/a; costs in gamma a^2/rho.
from fractions import Fraction as Fr
import random

def total(x, s, k):
    # total cost of all players when every player reduces min(k, x_i)
    n = len(x)
    y = [min(Fr(k), xi) for xi in x]
    return sum(yi * yi / 2 for yi in y) + n * (sum(x) - sum(y) + s)

def direct(x, s, rho, delta, gamma, pi):
    # costs from first principles with constant emissions (not normalised)
    n = len(x)
    a = pi / (gamma * (rho + delta))
    eb = [xi * a for xi in x]
    S = s * a / rho
    def tot(e):
        E = sum(e)
        return sum(gamma / (2 * rho) * (eb[i] - e[i]) ** 2 for i in range(n)) + \
            n * (pi * S / (rho + delta) + pi * E / (rho * (rho + delta)))
    eN = [max(Fr(0), eb[i] - a) for i in range(n)]
    eI = [max(Fr(0), eb[i] - n * a) for i in range(n)]
    return tot(eN), tot(eI), gamma * a * a / rho

random.seed(1)
worst = {}
for trial in range(20000):
    n = random.randint(1, 6)
    x = [Fr(random.randint(0, 40 * n), 20) for _ in range(n)]
    s = Fr(random.choice([0, 0, random.randint(0, 50)]), 10)
    N, D = total(x, s, 1), total(x, s, n)
    if D == 0:
        assert N == 0
        continue
    r = N / D
    bound = Fr(n * n, 2 * n - 1)
    assert r <= bound, (x, s, r)
    worst[n] = max(worst.get(n, 0), r)
    if trial < 200:
        rho, delta, gamma, pi = [Fr(random.randint(1, 9), random.randint(1, 9)) for _ in range(4)]
        dN, dI, unit = direct(x, s, rho, delta, gamma, pi)
        assert dN == N * unit and dI == D * unit
for n in sorted(worst):
    xs = [Fr(2 * n - 1, n)] * n
    att = total(xs, 0, 1) / total(xs, 0, n)
    xi = [Fr(n)] * n
    inte = total(xi, 0, 1) / total(xi, 0, n)
    print(n, float(worst[n]), att, Fr(n * n, 2 * n - 1), 'interior', inte, Fr(2*n*n-2*n+1, n*n))
```

## Audit

`python -m loopgt audit pollution_shapley`, entry
`LoopGT.PollutionShapley.PriceOfAnarchy.priceOfAnarchy`: `proved`; axioms `propext`,
`Classical.choice`, `Quot.sound`; not vacuous. The claim unit is a draft.

## Literature search

Searches, December 2026: "price of anarchy" with differential game, pollution, emissions,
linear-quadratic; Petrosjan and Zaccour with ratio or cost of noncooperation; price of anarchy of
public-good and emission-abatement games with quadratic cost and capacity bounds; price of
anarchy of transboundary and stock pollution games; follow-ups of [PZ03] with binding emission
bounds. The nearest work is [BZ11] (different model, see `claim.md`) and mean-field and
congestion results on unrelated models. None computes the ratio for [PZ03]'s model.
