import DisCoLean.Balanced
import DisCoLean.Symmetric.Layer

namespace DisCoLean.Symmetric

open Monoidal (Signature Ty Plumbing)
open CategoryTheory.ArrowBoundary (Hom)
variable {S : Signature} [DecidableEq S.Ob]

def Diagram (S : Signature) [DecidableEq S.Ob] := Monoidal.Diagram (Plumbing.permutation S)

namespace Diagram

  instance category : ABC.MonoidalCategory (Ty S) (Diagram S) :=
    inferInstanceAs (ABC.MonoidalCategory (Ty S) (Monoidal.Diagram (Plumbing.permutation S)))

  def box (b : S.Box) : Diagram S := Monoidal.Diagram.box b
  def dom (f : Diagram S) : Ty S := Monoidal.Diagram.dom f
  def cod (f : Diagram S) : Ty S := Monoidal.Diagram.cod f
  def id (X : Ty S) : Diagram S := Monoidal.Diagram.id X

  def comp (f g : Diagram S) (h : f.cod = g.dom := by typecheck) : Diagram S :=
    Monoidal.Diagram.comp f g h

  def tensor (f g : Diagram S) : Diagram S := Monoidal.Diagram.tensor f g

  /-- Identity plumbing is erased; it is never stored as an invalid layer. -/
  def permutation (p : Permutation S) : Diagram S :=
    if h : p = Permutation.id p.dom then id p.dom else Monoidal.Diagram.plumbing p h

  theorem swap_ne_id {X Y : Ty S} (h : X.length ≠ 0 ∧ Y.length ≠ 0) :
      Permutation.swap X Y ≠ Permutation.id (X.tensor Y) := sorry

  def swap (X Y : Ty S) : Diagram S :=
    if h : X.length ≠ 0 ∧ Y.length ≠ 0 then
      Monoidal.Diagram.plumbing (Permutation.swap X Y) (swap_ne_id h)
    else id (X.tensor Y)

  def braid (X Y : Ty S) : Hom (category (S := S)) (X.tensor Y) (Y.tensor X) :=
    ⟨swap X Y, sorry⟩

  def twist (X : Ty S) : Hom (category (S := S)) X X := ⟨id X, sorry⟩

  instance braidedCategory : ABC.BraidedCategory (Ty S) (Diagram S) where
    toSpacialCategory := { toMonoidalCategory := category }
    braid := braid
    braid_inverse X Y := ⟨swap Y X, sorry⟩

  /-- This map need not be injective: a full twist can become an identity. -/
  def fromBraided (f : Braided.Diagram S) : Hom (category (S := S)) f.dom f.cod := sorry

  def fromBalanced (f : Balanced.Diagram S) : Hom (category (S := S)) f.dom f.cod := sorry

  def cast (f : Monoidal.Diagram (Plumbing.ty S)) : Hom (category (S := S)) f.dom f.cod := sorry

  def steps (f : Diagram S) : List (Diagram S) := sorry

end Diagram
end DisCoLean.Symmetric
