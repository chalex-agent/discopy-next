import DisCoLean.Mathlib.CategoryTheory.Category.Normalisation

/-!
# Printing and normal forms, as `discopy.utils` and every module use them

A Python function that raises when a precondition fails, e.g. `then` on
arrows that do not compose, takes a proof of the precondition here, with
`typecheck` as its default, and a check in `__init__` is a field of the
structure: nothing returns its argument, `none` or a default where the
Python raises.

`Str` is Python's `__str__`, byte for byte, which the oracle compares and
`normal_form` keys its cycle check on. `Normalising` is a type with a chosen
`Setoid`, the equivalence its module compares by, and a normal form for it,
whose admissibility proof excludes the cases where `Diagram.normal_form`
raises. Its result bundles the original boundary.
-/

namespace DisCoLean

/-- Python's `__str__`. -/
class Str (α : Type u) where
  str : α → String

export Str (str)

/-- Discharges the precondition a function takes as an argument where the
Python raises: by computation on concrete terms, or from a hypothesis in
scope. It is the default of every such argument, so that a call on terms
that check needs no proof written out. -/
syntax "typecheck" : tactic

macro_rules | `(tactic| typecheck) => `(tactic| first | assumption | rfl | decide)

instance : Str String := ⟨id⟩

/- A normal form for the chosen `Setoid` of a type: a normal form is
equivalent to what it is the normal form of, and two terms with normal forms
are equivalent exactly when their normal forms are equal. -/
export CategoryTheory.ArrowBoundary (Normalising)

end DisCoLean
