module

public import __CHALLENGE_MODULE__

/-!
# Certificate of the challenge `__QUESTION__`

A solution of the direction `__SIDE__` may give the data of an instance in place of a proof
(`docs/domain_packs.md`, "Certificates checked in Lean"). `python -m loopgt certificate-proof`
writes its proof from the data: `check_sound` applied to the data and to `by decide +kernel`, in
which the kernel evaluates `check`. A wrong `check` or `check_sound` proves no solution, so this
file needs no review, but `check_sound` must be proved from the three standard axioms.

*   `Data` is built from `Int`, `Rat`, `Nat`, `Bool`, lists, products and structures. The JSON
    object of a structure or a product has the keys that
    `domains/__DOMAIN__/challenges/__QUESTION__/certificate.json` lists for it, in the order of its
    fields.
*   `check` is a `Bool` function by structural recursion, which the kernel can evaluate: no
    well-founded recursion, no `partial` and no `Float`.
*   `check_sound` says that what `check` accepts solves the direction.

Build on the challenge, the Setup, the Core and libraries alone.
-/

@[expose] public section

namespace __NAMESPACE__

/-- The data of a certificate: an instance, as a solver gives it. -/
structure Data where
  /-- The entries of the instance. -/
  entries : List Rat

/-- Whether `d` is a valid instance that solves the direction__AT__. -/
def check __PARAMETER__(d : Data) : Bool :=
  sorry

/-- What `check` accepts solves the direction. -/
theorem check_sound __PARAMETER__(d : Data) (h : check __ARGUMENT__d = true) :
    __CONCLUSION__ := by
  sorry

end __NAMESPACE__
