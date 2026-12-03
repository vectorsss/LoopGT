module

public import LoopGT.Domains.PollutionShapley.Setup

/-!
# Challenge `irrational_behavior_proof`

The question (`domains/pollution_shapley/questions.json`, Q9): does Yeung's
irrational-behavior-proof condition hold, in its form for costs, in every valid game of the
Setup, the games in which an emission bound binds included? For every player `i` and every
`t ≥ 0`,

  `F_i(S^0, 0) ≥ ∫_0^t e^{-ρτ} β_i(τ) dτ + e^{-ρt} F_i(S^I(t), t)`,

where `F_i` is the cost-to-go of player `i` at the Nash equilibrium (`Game.nashCost`), `S^I` the
cooperative stock (`Game.coopStock`) and `β_i` the IDP of [PZ03], (4), along it (`Game.idp`). A
player who receives the IDP up to time `t` and then faces noncooperative play from the
cooperative state `S^I(t)` bears no more cost than under noncooperation from the start.

The question is a yes-or-no question about every valid game at once, with no value to improve, so
the challenge is a conjecture: a solution proves `stmt`, the answer yes, or `¬ stmt`, the answer
no.

## Sources

* [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution cost
  reduction*, Journal of Economic Dynamics & Control 27 (2003) 381-398,
  https://doi.org/10.1016/S0165-1889(01)00053-7, the source of the sealed Setup: the model,
  the Shapley value, the IDP (4) and its time consistency, Definition 2, (3).
* [Y06] D. W. K. Yeung, *Technical note: "An irrational-behavior-proof condition in cooperative
  differential games"*, International Game Theory Review 8(4) (2006) 739-744,
  https://doi.org/10.1142/S0219198906001223, where the condition was posed, in its form for
  payoffs. Not read: the publisher's page refuses automated access; the bibliographic data are
  those of the DOI's Crossref record.
* [IK10] A. V. Iljina and N. V. Kozlovskaya, *D.W.K. Yeung's condition for the coalitional
  solution of the game of pollution cost reduction*, Contributions to Game Theory and
  Management 3 (2010) 171-181,
  https://cyberleninka.ru/article/n/d-w-k-yeung-s-condition-for-the-coalitional-solution-of-the-game-of-pollution-cost-reduction.
  Section 5 states the condition for costs as (26),
  `V_i(x(t_0)) ≥ e^{-ρ(t - t_0)} V_i(x^N(t)) + ∫_{t_0}^t e^{-ρ(τ - t_0)} β_i(τ) dτ`, "at any
  intermediate instant of time t", noting that "the sign of inequality is different, because
  every player seeks to decrease total costs"; `V_i` is the cost of player `i` playing alone
  ((21): `V_i(x) = V({i}, x, t)`), `x^N` the trajectory of the solution and `β_i` its
  distribution procedure, `ρ PMS_i - d/dt PMS_i` along `x^N` (Theorem 1). They prove (26), through
  (27), for the PMS-vector of every partition of the players in the model of [PZ03]. For the
  partition into one coalition the PMS-vector is the Shapley value of [PZ03] and `x^N` the
  cooperative trajectory, so (26) is the inequality above, with `t_0 = 0`. Their formulas come
  from first-order conditions with linear value functions, (8), (12) and (16), as those of [PZ03]
  do, so the proof covers the games in which no emission bound binds (`Game.InteriorEmissions`).
  The text on the page is an OCR of the printed article and its formulas are partly garbled;
  (26) above is read from it together with the definitions around it.

No published treatment of the games in which a bound binds is known
(`domains/pollution_shapley/frontier.md`, "Yeung's irrational-behavior-proof condition").

## The statement

`stmt` is built from the Setup alone, in the shape of the calibration target
`Stmt_timeConsistentIDP`, whose IDP it takes:

* `Witness`: some game is valid, so that the `Holds` part is not vacuous (`AGENTS.md`, rule 2).
* `Holds`: for every valid game, with no condition on `InteriorEmissions`, as the question asks,
  * a constant feedback Nash equilibrium `eN` (`Game.IsConstantFNE`) and an optimal profile `eI`
    of the grand coalition in `Γ(S^0, 0)` (`Game.IsCooperativeOptimal`) exist, so that the
    condition below is not vacuous for the game. The domain's lemmas `exists_isConstantFNE`
    (`Lemmas/Value.lean`) and `isCooperativeOptimal_coop` (`Lemmas/Cooperative.lean`) prove both
    for every valid game, so this part is known;
  * for every such `eN` and `eI`, every player `i` and every `t ≥ 0`, the discounted IDP
    `τ ↦ e^{-ρτ} β_i(τ)` is integrable on `[0, t]`, as in `Game.IsTimeConsistentIDP`, so that the
    integral is the integral of the condition and not Lean's default value `0`; and
    `∫_0^t e^{-ρτ} β_i(τ) dτ + e^{-ρt} F_i(S^I(t), t) ≤ F_i(S^0, 0)`.

`F_i(S, t)` is `Game.nashCost eN i S t`, valued at time `t`, so the factor `e^{-ρt}` brings
`F_i(S^I(t), t)` back to time `0`, as in [IK10], (26), and [PZ03], (3). The inequality is weak,
as in (26). The time range is `t ≥ 0`, the whole infinite horizon of the game, and `t = 0` gives
equality.

`¬ stmt` says that some valid game has a constant feedback Nash equilibrium `eN` and an optimal
cooperative profile `eI` such that, for some player `i` and some `t ≥ 0`, the discounted IDP is
not integrable on `[0, t]`, or the condition fails strictly. The `Witness` and existence parts are
true, so they are not a way to refute `stmt`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.Challenges.IrrationalBehaviorProof

open LoopGT.PollutionShapley MeasureTheory

/-- The conjecture: Yeung's irrational-behavior-proof condition ([Y06]), in the form for costs of
[IK10], (26), holds in every valid game, the games in which an emission bound binds included.
Some game is valid; and every valid game has a constant feedback Nash equilibrium `eN` and an
optimal cooperative profile `eI` from `S^0` at time `0`, and for every such `eN` and `eI`, every
player `i` and every `t ≥ 0`, the discounted IDP `e^{-ρτ} β_i(τ)` along the cooperative stock is
integrable on `[0, t]` and
`∫_0^t e^{-ρτ} β_i(τ) dτ + e^{-ρt} F_i(S^I(t), t) ≤ F_i(S^0, 0)`. -/
def stmt : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      (∃ eN, G.IsConstantFNE eN) ∧ (∃ eI, G.IsCooperativeOptimal eI G.initialStock 0) ∧
        ∀ eN, G.IsConstantFNE eN → ∀ eI, G.IsCooperativeOptimal eI G.initialStock 0 →
          ∀ i, ∀ t, 0 ≤ t →
            IntervalIntegrable
                (fun τ => Real.exp (-(G.discountRate * τ)) * G.idp eN eI i τ) volume 0 t ∧
              (∫ τ in (0 : ℝ)..t, Real.exp (-(G.discountRate * τ)) * G.idp eN eI i τ) +
                  Real.exp (-(G.discountRate * t)) * G.nashCost eN i (G.coopStock eI t) t ≤
                G.nashCost eN i G.initialStock 0)

end LoopGT.PollutionShapley.Challenges.IrrationalBehaviorProof
