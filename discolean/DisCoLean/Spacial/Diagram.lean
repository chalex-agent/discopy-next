import DisCoLean.Monoidal

/-!
# `discopy.spacial` diagrams

This level adds no syntax. Its current Python implementation still declares
scalar sliding failing: reuse interchange, without silently adding a scalar
sliding quotient or claiming `SpacialCategory.Laws`.
-/

namespace DisCoLean.Spacial

open Monoidal (Signature Ty Plumbing)

variable {S : Signature} [DecidableEq S.Ob]

abbrev Layer (S : Signature) [DecidableEq S.Ob] := Monoidal.Layer (Plumbing.ty S)

def Diagram (S : Signature) [DecidableEq S.Ob] := Monoidal.Diagram (Plumbing.ty S)

namespace Diagram

  instance category : ABC.SpacialCategory (Ty S) (Diagram S) where
    toMonoidalCategory := inferInstanceAs
      (ABC.MonoidalCategory (Ty S) (Monoidal.Diagram (Plumbing.ty S)))

  instance setoid : Setoid (Diagram S) :=
    inferInstanceAs (Setoid (Monoidal.Diagram (Plumbing.ty S)))

  def dom (f : Diagram S) : Ty S := Monoidal.Diagram.dom f
  def cod (f : Diagram S) : Ty S := Monoidal.Diagram.cod f
  def id (X : Ty S) : Diagram S := Monoidal.Diagram.id X
  def box (b : S.Box) : Diagram S := Monoidal.Diagram.box b

  def comp (f g : Diagram S) (h : f.cod = g.dom := by typecheck) : Diagram S :=
    Monoidal.Diagram.comp f g h

  def tensor (f g : Diagram S) : Diagram S := Monoidal.Diagram.tensor f g

  /-- No representation change; the scalar-sliding law is not asserted. -/
  def cast (f : Monoidal.Diagram (Plumbing.ty S)) : Diagram S := f

  theorem cast_respects {f g : Monoidal.Diagram (Plumbing.ty S)} (h : f ≈ g) :
      cast f ≈ cast g := h

end Diagram

end DisCoLean.Spacial
