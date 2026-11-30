# Lean dependencies (human decision)

Adding or bumping a dependency changes `lakefile.toml` and
`lake-manifest.json`, which are frozen, so a human does it.

## Current

| Dependency | Pin | Used by |
|---|---|---|
| Lean | `v4.36.0` (`lean-toolchain`) | everything |
| Mathlib | `v4.36.0` | domains that need it |
| [elazarg/GameTheory](https://github.com/elazarg/GameTheory) | commit `8aab006efb7d7242bf1920856443fdfca25f1f43` (2026-11-17) | domains that need it |

*   `LoopGT/Core.lean` imports nothing and the demo domain imports
    only the Core, so they build without Mathlib and without GameTheory.
*   GameTheory brings one dependency of its own,
    `elazarg/fixed-point-theorems-lean4`, which only its
    `GameTheory.Analysis` modules import.

## Rules for GameTheory

*   **The Core never imports it.** Whether to use it is decided per domain.
*   **Import the narrowest module**, for example `GameTheory.Core.Shapley`
    and not `GameTheory`. Lake compiles only what is imported, and only
    Mathlib has a prebuilt cache.
*   **Prefer it in proofs, not in the Setup.** A Setup that states its own
    definitions, literally from its source, needs no trust in the library:
    `Proofs.lean` imports GameTheory, relates the library's notions to the
    Setup's by lemmas, and then uses the library's theorems. The kernel
    checks all of it.
*   **Imported definitions are part of the Setup.** When a Setup does take
    a definition from GameTheory, that definition is trusted exactly like
    one we write. The Setup review lists every such definition with its
    module and checks it against the source of the domain, including
    orientation: the library states coalitional games, the core and
    convexity for worths, not costs.
*   **Stay on the pin.** The library has a single maintainer and changes
    often. A bump is a deliberate change with its own commit.

To bump it:

```bash
# 1. Change `rev` in lakefile.toml. Keep the Lean and Mathlib versions equal
#    to the ones the new commit builds with.
lake update GameTheory
lake build
# 2. Lock again, then audit every domain that imports GameTheory.
python -m loopgt freeze lock      # HUMAN
python -m loopgt audit <domain>
```

## What GameTheory provides

Reviewed at the pinned commit.

| Need | Module |
|---|---|
| Normal-form games, mixed strategies, Nash, CE and CCE, potential games | `GameTheory.Core` |
| Mixed Nash existence, minimax, refinements | `GameTheory.Analysis` |
| Brouwer and Kakutani fixed-point theorems | its dependency `elazarg/fixed-point-theorems-lean4` |
| Smoothness and price-of-anarchy bounds, congestion games | `GameTheory.Core.Welfare`, `GameTheory.Congestion` |
| Multiplicative weights to approximate CCE, fictitious play | `GameTheory.Analysis.Learning` |
| Coalitional games, the core, Shapley value axioms and uniqueness | `GameTheory.Core.Coalitional`, `GameTheory.Core.Shapley` |
| Convex games, balancedness, Banzhaf, bargaining, matching | `GameTheory.Cooperative` |
| Repeated and stochastic games | `GameTheory.Repeated`, `GameTheory.Stochastic` |
| Auctions, Groves mechanisms, revenue equivalence | `GameTheory.Mechanism` |
| Checked rational certificates for bimatrix Nash | `GameTheory.Finite` |

What it does not cover: opinion dynamics, mean-field games, Stackelberg
theory beyond an example, continuous-action games (Rosen, Glicksberg),
differential games.

Its source files use Lean's module system, as ours do (`docs/style.md`).

## Other sources

*   `math-xmum/Gametheory` (Scarf, Brouwer, Nash; ICML 2026) on Lean 4.22.
    An alternative source of Brouwer and Nash existence on an older
    toolchain.
*   Literature axioms (`registry/`): quick, but every result that uses one
    drops to L3.
