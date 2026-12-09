import DisCoLean.Spacial
import DisCoLean.Braided.Layer

/-!
# `discopy.braided` diagrams

Layers and paths are inherited from `monoidal`, at braid-word plumbing.
Only the plumbing carries Garside coordinates. Arbitrary boxes remain free;
this scaffold does not assert the laws Python declares failing, notably
braid naturality and scalar sliding.
-/

namespace DisCoLean.Braided

open Monoidal (Signature Ty Plumbing)
open CategoryTheory.ArrowBoundary (Hom)

variable {S : Signature} [DecidableEq S.Ob]

def Diagram (S : Signature) [DecidableEq S.Ob] :=
  Monoidal.Diagram (Plumbing.braidWord S)

namespace Diagram

  instance monoidalCategory : ABC.MonoidalCategory (Ty S) (Diagram S) :=
    inferInstanceAs (ABC.MonoidalCategory (Ty S) (Monoidal.Diagram (Plumbing.braidWord S)))

  def dom (f : Diagram S) : Ty S := Monoidal.Diagram.dom f
  def cod (f : Diagram S) : Ty S := Monoidal.Diagram.cod f
  def id (X : Ty S) : Diagram S := Monoidal.Diagram.id X
  def box (b : S.Box) : Diagram S := Monoidal.Diagram.box b

  def comp (f g : Diagram S) (h : f.cod = g.dom := by typecheck) : Diagram S :=
    Monoidal.Diagram.comp f g h

  def tensor (f g : Diagram S) : Diagram S := Monoidal.Diagram.tensor f g

  /-- Identity braid plumbing is an empty path, not an identity-only layer. -/
  def braidWord (b : BraidWord S) : Diagram S :=
    if h : b = BraidWord.id b.dom then id b.dom else Monoidal.Diagram.plumbing b h

  /-- The hexagon on arbitrary blocks; construction is still a stub. -/
  def braid (X Y : Ty S) : Hom (monoidalCategory (S := S)) (X.tensor Y) (Y.tensor X) := sorry

  def braid_inverse (X Y : Ty S) :
      Hom (monoidalCategory (S := S)) (Y.tensor X) (X.tensor Y) := sorry

  instance category : ABC.BraidedCategory (Ty S) (Diagram S) where
    toSpacialCategory := { toMonoidalCategory := monoidalCategory }
    braid := braid
    braid_inverse := braid_inverse

  /-- Changing levels packages the source boundaries with the target arrow.
  The implementation will map identity plumbing to identity braid words. -/
  def cast (f : Monoidal.Diagram (Plumbing.ty S)) :
      Hom (category (S := S)) f.dom f.cod := sorry

end Diagram

end DisCoLean.Braided
