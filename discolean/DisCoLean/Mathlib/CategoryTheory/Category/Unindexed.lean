/-
Copyright (c) 2026 nightmare6728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: nightmare6728
-/
module

public import DisCoLean.Mathlib.CategoryTheory.Category.ArrowBoundary

/-! # Category operations on unindexed arrows -/

@[expose] public section

namespace CategoryTheory

open ArrowBoundary (Hom)

/-- Category operations whose raw arrows carry their own boundaries.
The laws can subsequently use equality or a chosen setoid. -/
class UnindexedCategory (Ob : outParam (Type u)) (Ar : Type v) extends
    ArrowBoundary Ob Ar where
  id : (A : Ob) → Hom toArrowBoundary A A
  comp : {A B C : Ob} → Hom toArrowBoundary A B →
    Hom toArrowBoundary B C → Hom toArrowBoundary A C

instance : ArrowBoundaryClass (UnindexedCategory Ob Ar) Ob Ar :=
  ⟨fun C => C.toArrowBoundary⟩

end CategoryTheory
