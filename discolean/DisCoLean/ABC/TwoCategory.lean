import DisCoLean.ABC.Presentation
import DisCoLean.Mathlib.CategoryTheory.TwoCategory.Unindexed

namespace DisCoLean.ABC.MonoidalCategory

  variable {C0 : Type u} {C1 : Type v}

  /-- Delooping: the objects already form a category on a single region.
  Semantic models use this same construction, without finite syntax. -/
  def toTwoCategory (C : MonoidalCategory C0 C1) :
      CategoryTheory.UnindexedTwoCategory Unit C0 C1 where
    objects := {
      dom _ := ()
      cod _ := ()
      id _ := ⟨C.unitOb, rfl, rfl⟩
      comp X Y := ⟨C.tensorOb X.val Y.val, rfl, rfl⟩ }
    arrows := C.toUnindexedCategory
    parallel _ := ⟨rfl, rfl⟩
    horizontal := C.tensor

  /-- Full 2-category laws require bifunctoriality too; a merely premonoidal
  model does not receive this theorem without its full Laws witness. -/
  theorem toTwoCategory_laws (C : Model C0 C1) (h : C.Laws) :
      @CategoryTheory.UnindexedTwoCategory.Laws Unit C0 C1
        C.toMonoidalCategory.toTwoCategory C.toSetoid := sorry

end DisCoLean.ABC.MonoidalCategory
