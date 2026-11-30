module

public import __DOMAIN_MODULE__.Setup

/-!
# Challenge `__QUESTION__`

What the question asks, in one paragraph: the quantity, over which instances of the Setup, and its
best published bounds.

A solution with the value `c : __TYPE__` proves `lower c`, a lower bound above the published one,
or `upper c`, an upper bound below the published one. State each side through the predicate of
`LoopGT.Core` that `domains/__DOMAIN__/challenges/__QUESTION__.json` names, from the Setup alone,
and define here the published bound that it must beat, with its citation. Remove a side that the
challenge does not have, here and in the JSON file. Build on nothing but the Setup, the Core and
libraries: the domain's module leaves this file out, and the statement of every solution imports
it.
-/

@[expose] public section

noncomputable section

namespace __NAMESPACE__

/-- `c` is a lower bound above the published one, which this docstring cites. -/
def lower (c : __TYPE__) : Prop :=
  sorry

/-- `c` is an upper bound below the published one, which this docstring cites. -/
def upper (c : __TYPE__) : Prop :=
  sorry

end __NAMESPACE__
