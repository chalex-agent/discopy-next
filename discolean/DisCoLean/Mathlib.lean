import Mathlib.CategoryTheory.Category.Basic
import DisCoLean.ABC

/-!
# Compiled categories are categories of Mathlib

A `Category` of `discopy.abc` with its laws is a category of Mathlib on its
objects: the morphisms from `A` to `B` are those with this boundary, and the
laws of Mathlib are those compiled from `discopy.abc.Category`.
-/

namespace DisCoLean.ABC.Category

/-- Equality: the laws here hold on the nose, so `≈` is `=`. -/
local instance (priority := low) onTheNose {α : Sort _} : Setoid α :=
  ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩

universe u v

variable {C0 : Type u} {C1 : Type v}

/-- The objects of a category, as the type a category of Mathlib is on. -/
structure Obj (C : Category C0 C1) : Type u where
  ob : C0

/-- A category with its laws, as a category of Mathlib. -/
def toMathlib (C : Category C0 C1) (laws : C.Laws) :
    CategoryTheory.Category.{v} C.Obj where
  Hom A B := CategoryTheory.ArrowBoundary.Hom C.toArrowBoundary A.ob B.ob
  id A := C.id A.ob
  comp f g := C.comp f g
  id_comp f := Subtype.ext <| (laws.unitality _ _ f).1
  comp_id f := Subtype.ext <| (laws.unitality _ _ f).2.symm
  assoc f g h := Subtype.ext <| laws.associativity _ _ _ _ f g h

end DisCoLean.ABC.Category
