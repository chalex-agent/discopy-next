/-
Copyright (c) 2026 nightmare6728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: nightmare6728
-/
module

public import Mathlib.Order.Setoid.Basic

/-!
# Arrows with extrinsic boundaries

An arrow family records the source and target of unindexed arrows. Its hom
types package a raw arrow with proofs of its boundary; they do not identify
or quotient arrows. Operations can consume these hom types while programs
may continue to store and manipulate raw arrows.
-/

@[expose] public section

namespace CategoryTheory

universe u v

/-- A family of raw arrows with their source and target. -/
class ArrowBoundary (Ob : outParam (Type u)) (Ar : Type v) where
  dom : Ar → Ob
  cod : Ar → Ob

/-- Bundled structures that expose the same raw arrows and boundaries. -/
class ArrowBoundaryClass (C : Type*) (Ob : outParam (Type u))
    (Ar : outParam (Type v)) where
  boundary : C → ArrowBoundary Ob Ar

instance : ArrowBoundaryClass (ArrowBoundary Ob Ar) Ob Ar := ⟨id⟩

namespace ArrowBoundary

/-- The unindexed arrow type of a boundary family. -/
abbrev Ar {Ob : Type u} {α : Type v} (_C : ArrowBoundary Ob α) := α

/-- Raw arrows whose source and target are the specified objects. -/
abbrev Hom {Ob : Type u} {Ar : Type v} {C : Type*}
    [ArrowBoundaryClass C Ob Ar] (cat : C) (A B : Ob) :=
  { f : Ar // (ArrowBoundaryClass.boundary cat).dom f = A ∧
    (ArrowBoundaryClass.boundary cat).cod f = B }

variable {Ob : Type u} {Ar : Type v} {C : ArrowBoundary Ob Ar} {A B : Ob}

@[simp] theorem Hom.dom (f : Hom C A B) : C.dom f.val = A := f.property.1
@[simp] theorem Hom.cod (f : Hom C A B) : C.cod f.val = B := f.property.2

/-- Change boundary witnesses without transporting the underlying arrow. -/
def Hom.cast {A' B' : Ob} (f : Hom C A B) (dom : A = A') (cod : B = B') : Hom C A' B' :=
  ⟨f.val, f.property.1.trans dom, f.property.2.trans cod⟩

@[simp] theorem Hom.cast_val {A' B' : Ob} (f : Hom C A B) (dom : A = A') (cod : B = B') :
    (f.cast dom cod).val = f.val := rfl

/-- Forget only the boundary proofs when comparing arrows. -/
instance [Setoid Ar] : Setoid (Hom C A B) :=
  ⟨fun f g => f.val ≈ g.val,
    ⟨fun _ => Setoid.refl _, fun h => Setoid.symm h,
      fun h k => Setoid.trans h k⟩⟩

end ArrowBoundary
end CategoryTheory
