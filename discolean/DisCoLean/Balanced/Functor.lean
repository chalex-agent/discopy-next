import DisCoLean.Balanced.Model

namespace DisCoLean.Balanced

open CategoryTheory.ArrowBoundary (Hom)
variable {S : Monoidal.Signature} [DecidableEq S.Ob] {Ob Ar : Type}

abbrev Functor (S : Monoidal.Signature) (Ob Ar : Type)
    [C : ABC.BalancedCategory Ob Ar] :=
  @Monoidal.Functor S Ob Ar C.toMonoidalCategory

namespace Functor

  section Evaluation

  variable [C : ABC.BalancedCategory Ob Ar]

  /-- Extend the generator map by interpreting atomic signed twists through
  the balanced operations, rather than asking users for another box map. -/
  def extend (F : Functor S Ob Ar) :
      @Braided.Functor (signature S) Ob Ar C.toBraidedCategory where
    ob := F.ob
    ar b := match b with
      | .inl b => F.ar b
      | .inr t =>
        let image := if t.is_dagger then C.twist_inverse (F.mapTy t.dom)
          else C.twist (F.mapTy t.dom)
        ⟨image.val, sorry⟩

  def map (F : Functor S Ob Ar) (f : Diagram S) :
      Hom C (F.mapTy f.dom) (F.mapTy f.cod) := Braided.Functor.map (extend F) f

  end Evaluation

  def toModel (D : ABC.BalancedCategory.Model Ob Ar) (_laws : D.Laws)
      (F : @Functor S Ob Ar D.toBalancedCategory) :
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
    map_twist := sorry
    map_twist_inverse := sorry

end Functor
end DisCoLean.Balanced
