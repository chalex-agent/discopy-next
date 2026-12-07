import DisCoLean.ABC.Model

/-!
# Balanced and symmetric interfaces

Handwritten companions of the generated ABC until its compiler handles
inverse twisting and finite permutation rules. Inverse twist is an operation
on objects: a balanced semantic category need not have a global dagger.
Finite permutation plumbing implements the symmetric interface; it is not a
requirement on the representation of every semantic category.
-/

namespace DisCoLean.ABC

open CategoryTheory.ArrowBoundary (Hom)

universe u v u' v'
variable {C0 : Type u} {C1 : Type v} {D0 : Type u'} {D1 : Type v'}

class BalancedCategory (C0 : outParam (Type u)) (C1 : Type v) extends
    BraidedCategory C0 C1 where
  twist : (X : C0) → Hom toArrowBoundary X X
  twist_inverse : (X : C0) → Hom toArrowBoundary X X

instance : CategoryTheory.ArrowBoundaryClass (BalancedCategory C0 C1) C0 C1 :=
  ⟨fun C => C.toArrowBoundary⟩

class BalancedCategory.Laws (C : BalancedCategory C0 C1) [Setoid C1] : Prop extends
    toBraidedCategory : BraidedCategory.Laws C.toBraidedCategory where
  twist_unit : (C.twist C.unitOb).val ≈ (C.id C.unitOb).val
  twist_naturality : ∀ {A B} (f : Hom C A B),
    (C.comp f (C.twist B)).val ≈ (C.comp (C.twist A) f).val
  balanced_twist : ∀ X Y, (C.twist (C.tensorOb X Y)).val ≈
    (C.comp (C.comp (C.braid X Y) (C.tensor (C.twist Y) (C.twist X)))
      (C.braid Y X)).val
  twist_then_inverse : ∀ X,
    (C.comp (C.twist X) (C.twist_inverse X)).val ≈ (C.id X).val
  inverse_then_twist : ∀ X,
    (C.comp (C.twist_inverse X) (C.twist X)).val ≈ (C.id X).val

class BalancedCategory.Model (C0 : outParam (Type u)) (C1 : Type v) extends
    BalancedCategory C0 C1, toBraidedCategoryModel : BraidedCategory.Model C0 C1

instance : CategoryTheory.ArrowBoundaryClass (BalancedCategory.Model C0 C1) C0 C1 :=
  ⟨fun C => C.toArrowBoundary⟩

abbrev BalancedCategory.Model.Laws (C : BalancedCategory.Model C0 C1) :=
  @BalancedCategory.Laws C0 C1 C.toBalancedCategory C.toSetoid

structure BalancedCategory.Model.Functor (C : BalancedCategory.Model C0 C1)
    (D : BalancedCategory.Model D0 D1) extends
    toBraidedCategory : C.toBraidedCategoryModel.Functor D.toBraidedCategoryModel where
  map_twist : ∀ X, D.r (map (C.twist X)).val (D.twist (ob X)).val
  map_twist_inverse : ∀ X, D.r (map (C.twist_inverse X)).val (D.twist_inverse (ob X)).val

class SymmetricCategory (C0 : outParam (Type u)) (C1 : Type v) extends
    BalancedCategory C0 C1 where
  swap : (X Y : C0) → Hom toArrowBoundary (tensorOb X Y) (tensorOb Y X)

instance : CategoryTheory.ArrowBoundaryClass (SymmetricCategory C0 C1) C0 C1 :=
  ⟨fun C => C.toArrowBoundary⟩

class SymmetricCategory.Laws (C : SymmetricCategory C0 C1) [Setoid C1] : Prop extends
    toBalancedCategory : BalancedCategory.Laws C.toBalancedCategory where
  braid_is_swap : ∀ X Y, (C.braid X Y).val ≈ (C.swap X Y).val
  swap_inverse : ∀ X Y,
    (C.comp (C.swap X Y) (C.swap Y X)).val ≈ (C.id (C.tensorOb X Y)).val
  twist_is_id : ∀ X, (C.twist X).val ≈ (C.id X).val

class SymmetricCategory.Model (C0 : outParam (Type u)) (C1 : Type v) extends
    SymmetricCategory C0 C1, toBalancedCategoryModel : BalancedCategory.Model C0 C1

instance : CategoryTheory.ArrowBoundaryClass (SymmetricCategory.Model C0 C1) C0 C1 :=
  ⟨fun C => C.toArrowBoundary⟩

abbrev SymmetricCategory.Model.Laws (C : SymmetricCategory.Model C0 C1) :=
  @SymmetricCategory.Laws C0 C1 C.toSymmetricCategory C.toSetoid

structure SymmetricCategory.Model.Functor (C : SymmetricCategory.Model C0 C1)
    (D : SymmetricCategory.Model D0 D1) extends
    toBalancedCategory : C.toBalancedCategoryModel.Functor D.toBalancedCategoryModel where
  map_swap : ∀ X Y, D.r (map (C.swap X Y)).val (D.swap (ob X) (ob Y)).val

end DisCoLean.ABC
