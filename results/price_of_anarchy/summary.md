# The price of anarchy of the Petrosjan-Zaccour pollution game is n²/(2n-1)

**Statement.** In every valid game of the model of Petrosjan and Zaccour (JEDC 2003, Section 5)
with `n` players, whether or not an emission bound binds, and in every subgame `Γ(S, t)`, the
total cost of the players at the constant feedback Nash equilibrium is at most `n² / (2n - 1)`
times the minimal total cost of the grand coalition. For every `n` some game attains the bound
(`ē_i = (2 - 1/n) π / (γ (ρ + δ))` for every player, zero initial stock), so the price of anarchy
is unbounded over the model. Under the interior condition of the calibration
(`ē_i ≥ n π / (γ (ρ + δ))`, no bound binds) the sharp bound is `(2n² - 2n + 1) / n² < 2`, also
attained, and for `n ≥ 2` it is strictly smaller than `n² / (2n - 1)`.

**Trust level.** L1: `priceOfAnarchy` is proved in Lean against the sealed Setup.

**Audit.** `python -m loopgt audit pollution_shapley`, entry
`LoopGT.PollutionShapley.PriceOfAnarchy.priceOfAnarchy`: `proved`; axioms `propext`,
`Classical.choice`, `Quot.sound`; not vacuous.

**Review level.** `draft`: the claim unit is neither sealed nor frozen. The Setup is at level
`agent`.

**Why it matters.** The price of anarchy measures what noncooperation costs, and so what the
cooperative agreement that Petrosjan and Zaccour allocate by the Shapley value is worth. Their
closed forms, valid when no emission bound binds, give a loss below a factor `2` for any number of
players. The claim shows that this picture depends on the interior condition: once the grand
coalition would like a player to emit less than zero, which happens when the players' maximal
emissions are moderate (between `π / (γ (ρ + δ))` and `n` times that), the loss reaches
`n² / (2n - 1) ≈ n/2`, so the gain from cooperation grows without bound in the number of
players. The bound is exact for every `n`, holds in every subgame, and names the worst games.
It also complements the price of anarchy that Başar and Zhu (Dynamic Games and Applications
2011) study in linear-quadratic games with a quadratic state cost and unbounded controls, a
different model.
