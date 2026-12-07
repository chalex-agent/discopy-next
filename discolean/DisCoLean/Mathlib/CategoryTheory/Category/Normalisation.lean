/-
Copyright (c) 2026 nightmare6728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: nightmare6728
-/
module

public import DisCoLean.Mathlib.CategoryTheory.Category.ArrowBoundary

/-! # Normalisation on a specified domain, without quotients -/

@[expose] public section

namespace CategoryTheory.ArrowBoundary

/-- A normal form on a specified domain. Typing is preserved by the
result type, and the proof of admissibility is erased during execution. -/
class Normalising {Ob : Type u} {Ar : Type v}
    (C : ArrowBoundary Ob Ar) [Setoid Ar] where
  normalisable : Ar → Prop
  normalForm : (f : Ar) → {_h : normalisable f} → Hom C (C.dom f) (C.cod f)
  sound : ∀ (f : Ar) (hf : normalisable f),
    (normalForm f (_h := hf)).val ≈ f
  complete : ∀ (f g : Ar) (hf : normalisable f) (hg : normalisable g),
    f ≈ g ↔ (normalForm f (_h := hf)).val = (normalForm g (_h := hg)).val

end CategoryTheory.ArrowBoundary
