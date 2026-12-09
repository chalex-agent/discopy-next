import DisCoLean.Braided.Model

namespace DisCoLean.Braided

open CategoryTheory.ArrowBoundary (Hom)
variable {S : Monoidal.Signature} [DecidableEq S.Ob] {Ob Ar : Type}

/-- Only plumbing evaluation changes; generator interpretation is inherited. -/
abbrev Functor (S : Monoidal.Signature) (Ob Ar : Type)
    [C : ABC.BraidedCategory Ob Ar] :=
  @Monoidal.Functor S Ob Ar C.toMonoidalCategory

namespace Functor

  section Evaluation

  variable [C : ABC.BraidedCategory Ob Ar]

  /-- Interpret canonical braid coordinates using the target's braidings.
  The algorithm is a computational stub, not a new kind of semantic generator. -/
  def mapPlumbing (F : Functor S Ob Ar) (p : BraidWord S) :
      Hom C (F.mapTy p.dom) (F.mapTy p.cod) := sorry

  def map (F : Functor S Ob Ar) (f : Diagram S) :
      Hom C (F.mapTy f.dom) (F.mapTy f.cod) := F.mapWith (mapPlumbing F) f

  end Evaluation

  def toModel (D : ABC.BraidedCategory.Model Ob Ar) (_laws : D.Laws)
      (F : @Functor S Ob Ar D.toBraidedCategory) :
      (Diagram.model (S := S)).Functor D where
    ob := F.mapTy
    map f := (map F f.val).cast (congrArg F.mapTy f.property.1)
      (congrArg F.mapTy f.property.2)
    respects := sorry
    map_id := sorry
    map_comp := sorry
    map_tensor := sorry
    ob_tensorOb := sorry
    ob_unitOb := sorry
    map_braid := sorry
    map_braid_inverse := sorry

end Functor
end DisCoLean.Braided
