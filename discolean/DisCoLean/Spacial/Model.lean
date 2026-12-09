import DisCoLean.Spacial.Diagram
import DisCoLean.Monoidal.Model

namespace DisCoLean.Spacial.Diagram

  variable {S : Monoidal.Signature} [DecidableEq S.Ob]

  def model : ABC.SpacialCategory.Model (Monoidal.Ty S) (Diagram S) where
    toSpacialCategory := category
    toSetoid := setoid
    equiv_boundary := (Monoidal.Diagram.model (P := Monoidal.Plumbing.ty S)).equiv_boundary

  /-- Python declares scalar sliding broken; expose, but do not assert it. -/
  abbrev Laws := (model (S := S)).Laws

  theorem monoidalLaws : (model (S := S)).toMonoidalCategoryModel.Laws :=
    Monoidal.Diagram.model_laws

end DisCoLean.Spacial.Diagram
