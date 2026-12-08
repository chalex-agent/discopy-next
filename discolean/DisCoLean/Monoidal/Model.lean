import DisCoLean.Monoidal.Congruence
import DisCoLean.ABC.Presentation

namespace DisCoLean.Monoidal.Diagram

variable {S : Signature} {P : Plumbing S} [DecidableEq S.Ob]

/-- A model owns both its operations and its chosen relation. -/
def model : ABC.MonoidalCategory.Model (Ty S) (Diagram P) where
  toMonoidalCategory := category
  toSetoid := setoid
  equiv_boundary h := by
    obtain ⟨dom, cod⟩ := boundary_of_equiv (P := P) h
    exact Prod.ext dom cod

theorem model_laws [P.Strict] : (model (P := P)).Laws := laws

end DisCoLean.Monoidal.Diagram
