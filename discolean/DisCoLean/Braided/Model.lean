import DisCoLean.Braided.Congruence
import DisCoLean.ABC.Presentation

namespace DisCoLean.Braided.Diagram

  variable {S : Monoidal.Signature} [DecidableEq S.Ob]

  def model : ABC.BraidedCategory.Model (Monoidal.Ty S) (Diagram S) where
    toBraidedCategory := category
    toSetoid := setoid
    equiv_boundary := (Monoidal.Diagram.model (P := Plumbing.braidWord S)).equiv_boundary

  /-- Python declares naturality broken; no full Laws instance is installed. -/
  abbrev Laws := (model (S := S)).Laws

  theorem model_monoidalLaws :
      (model (S := S)).toSpacialCategoryModel.toMonoidalCategoryModel.Laws := monoidalLaws

end DisCoLean.Braided.Diagram
