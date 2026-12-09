import DisCoLean.Spacial.Model

namespace DisCoLean.Spacial

open CategoryTheory.ArrowBoundary (Hom)
variable {S : Monoidal.Signature} [DecidableEq S.Ob] {Ob Ar : Type}

/-- No new generators or plumbing are introduced at this level. -/
abbrev Functor (S : Monoidal.Signature) (Ob Ar : Type)
    [C : ABC.SpacialCategory Ob Ar] :=
  @Monoidal.Functor S Ob Ar C.toMonoidalCategory

namespace Functor

  def toModel (D : ABC.SpacialCategory.Model Ob Ar) (laws : D.Laws)
      (F : @Functor S Ob Ar D.toSpacialCategory) :
      (Diagram.model (S := S)).Functor D where
    toMonoidalCategory := Monoidal.Functor.toModel D.toMonoidalCategoryModel
      laws.toMonoidalCategory F

end Functor
end DisCoLean.Spacial
