module

public import __CLAIM_MODULE__

/-!
# Claim `__CLAIM__`: proof

Agent-editable. `__THEOREM__` proves `__STATEMENT__`. Helper lemmas go here or in other files of
this folder, in the claim's namespace. The domain's module does not depend on this file:
`python -m loopgt audit __DOMAIN__` builds it on its own.
-/

@[expose] public section

namespace __NAMESPACE__

theorem __THEOREM__ : __STATEMENT__ := by
  sorry

end __NAMESPACE__
