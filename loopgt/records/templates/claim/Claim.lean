module

public import __DOMAIN_MODULE__.Setup

/-!
# Claim `__CLAIM__`

What the claim says, in one paragraph, and the strongest known baseline with its citation.

Definitions and the statement only. The proof is `__THEOREM__` in `__CAMEL__/Proof.lean`, which
this file never imports. Import nothing that a later change could alter: the Setup, the Core,
libraries. Everything lives in the claim's namespace, so that no other claim shares a name. A
definition there cannot be called with a dot on a Setup type: write `IsFoo G`, not
`G.IsFoo`.

`Holds`, `Bounded`, `Weaker`, `StrictlyWeaker`, `NeverExceeds` and `LowersUpperBound` hold
vacuously where no valid instance satisfies the condition, so the statement states beside each, as
a conjunct, that one does: `Witness F cond ∧ Bounded F cond quantity bound`, and `Witness F old`
beside `Weaker F new old` or `StrictlyWeaker F new old`. The audit reports it as `vacuous`
otherwise.
-/

@[expose] public section

noncomputable section

namespace __NAMESPACE__

/-- The statement, in words. -/
def __STATEMENT__ : Prop :=
  sorry

end __NAMESPACE__
