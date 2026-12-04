import DisCoLean.ABC

/-! Compile-time checks of the public raw-arrow / typed-hom interface. -/

open DisCoLean.ABC
open CategoryTheory.ArrowBoundary (Hom)

universe u v

section Category

variable {C0 : Type u} {C1 : Type v}
  (C : Category (C0 := C0) (C1 := C1)) (A B D : C0)

example : C.Ar = C1 := rfl

example : Hom C A B = {f : C1 // C.dom f = A ∧ C.cod f = B} := rfl

example [Setoid C1] (f g : Hom C A B) : (f ≈ g) ↔ f.val ≈ g.val := Iff.rfl

example (f : Hom C A B) (g : Hom C B D) : Hom C A D := C.comp f g

-- Raw programs supply their typing evidence only at the operation boundary.
example (f g : C1) (h : C.cod f = C.dom g) : Hom C (C.dom f) (C.cod g) :=
  C.comp ⟨f, rfl, rfl⟩ ⟨g, h.symm, rfl⟩

variable (f : Hom C A B) (g : Hom C B D)

#check_failure C.comp f.val g.val
#check_failure C.comp g f

example {A' B' : C0} (dom : A = A') (cod : B = B') :
    (f.cast dom cod).val = f.val := rfl

end Category

section Monoidal

variable {C0 : Type u} {C1 : Type v}
  (C : MonoidalCategory (C0 := C0) (C1 := C1))
  (A B D E : C0) (f : Hom C A B) (g : Hom C D E)

example : Hom C (C.tensorOb A D) (C.tensorOb B E) := C.tensor f g

-- The parent uses exactly the same underlying arrows and boundary witnesses.
example : Hom C.toCategory A B := f

example : Hom C A B := C.toCategory.comp (C.id A) f

end Monoidal
