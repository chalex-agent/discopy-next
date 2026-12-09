import DisCoLean.ABC.Model
import DisCoLean.Mathlib.CategoryTheory.Category.Normalisation

/-! # Optional capabilities shared by syntax and semantic models -/

namespace DisCoLean.ABC.Category.Model

  open CategoryTheory.ArrowBoundary (Hom)

  variable {C0 : Type u} {C1 : Type v} (C : Category.Model C0 C1)

  /-- Normalisation is optional and preserves boundaries by construction. -/
  abbrev Normalising :=
    @CategoryTheory.ArrowBoundary.Normalising C0 C1 C.toArrowBoundary C.toSetoid

  def equiv? [DecidableRel C.r] (f g : C1) : Bool := decide (C.r f g)

  theorem equiv?_correct [DecidableRel C.r] (f g : C1) :
      C.equiv? f g = true ↔ C.r f g := by simp [equiv?]

  /-- A term presentation may cover only selected boundaries, such as the
  single-output diagrams of the kappa calculus. Semantic models need no terms. -/
  class TermRepresentation (admissible : C0 → C0 → Prop) where
    Term : Type v
    boundary : CategoryTheory.ArrowBoundary C0 Term
    eval : {A B : C0} → Hom boundary A B → Hom C A B
    quote : {A B : C0} → admissible A B → Hom C A B → Hom boundary A B
    eval_quote : ∀ {A B} (h : admissible A B) (f : Hom C A B),
      C.r (eval (quote h f)).val f.val

end DisCoLean.ABC.Category.Model
