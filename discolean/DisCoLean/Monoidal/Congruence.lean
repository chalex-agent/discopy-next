import Mathlib.Logic.Relation
import DisCoLean.Monoidal.Diagram

namespace DisCoLean.Monoidal.Diagram

variable {S : Signature} {P : Plumbing S}

/-- The relation is chosen on the syntax, not imposed by a quotient. -/
def Interchangeable (f g : Diagram P) : Prop :=
  Relation.EqvGen (fun f g => g ∈ steps f) f g

instance setoid : Setoid (Diagram P) := ⟨Interchangeable, sorry⟩

/-- This class includes congruence for composition and tensor as well as
their laws. Later levels may reuse it only for this same relation. -/
theorem laws : ABC.MonoidalCategory.Laws (category (P := P)) := sorry

end DisCoLean.Monoidal.Diagram
