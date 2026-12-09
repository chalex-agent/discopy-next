import DisCoLean.Braided
import DisCoLean.Balanced.Layer

/-!
# `discopy.balanced` diagrams

Balanced diagrams use the same braid-word plumbing as braided diagrams.
The box signature is extended by signed atomic twists. Their naturality
is not built into the representation, matching Python's free twist boxes.
The model companion assembles the inherited braided operations and the
typed twisting interface into the balanced contract.
-/

namespace DisCoLean.Balanced

open Monoidal (Signature Ty)
open CategoryTheory.ArrowBoundary (Hom)

variable {S : Signature} [DecidableEq S.Ob]

def Diagram (S : Signature) [DecidableEq S.Ob] := Braided.Diagram (signature S)

namespace Diagram

  instance category : ABC.BraidedCategory (Ty S) (Diagram S) :=
    inferInstanceAs (ABC.BraidedCategory (Ty (signature S)) (Braided.Diagram (signature S)))

  def dom (f : Diagram S) : Ty S := Braided.Diagram.dom (S := signature S) f
  def cod (f : Diagram S) : Ty S := Braided.Diagram.cod (S := signature S) f
  def id (X : Ty S) : Diagram S := Braided.Diagram.id X
  def box (b : S.Box) : Diagram S := Braided.Diagram.box (.inl b)

  def comp (f g : Diagram S) (h : f.cod = g.dom := by typecheck) : Diagram S :=
    Braided.Diagram.comp f g h

  def tensor (f g : Diagram S) : Diagram S := Braided.Diagram.tensor f g

  def braid (X Y : Ty S) : Hom (category (S := S)) (X.tensor Y) (Y.tensor X) :=
    category.braid X Y

  def braid_inverse (X Y : Ty S) : Hom (category (S := S)) (Y.tensor X) (X.tensor Y) :=
    category.braid_inverse X Y

  /-- The primitive twisting rule, with its boundary witnesses bundled. -/
  def twisting (t : Twist S) : Hom (category (S := S)) t.dom t.dom :=
    ⟨Braided.Diagram.box (.inr t), sorry⟩

  /-- The recursive twist of a composite type uses braids and atomic twists,
  as `balanced.Diagram.twist`; it is not an additional primitive box. -/
  def twist (X : Ty S) : Hom (category (S := S)) X X := sorry

  /-- Include a braided diagram by extending its box alphabet, retaining its
  braid plumbing. This is not a quotient or an identification of levels. -/
  def cast (f : Braided.Diagram S) : Hom (category (S := S)) f.dom f.cod := sorry

end Diagram

end DisCoLean.Balanced
