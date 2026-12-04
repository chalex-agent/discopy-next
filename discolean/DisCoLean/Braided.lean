import DisCoLean.Spacial
import DisCoLean.Braided.BraidWord

/-!
# `discopy.braided`

Layers and paths are inherited from `monoidal`, at braid-word plumbing.
Only the plumbing carries Garside coordinates. Arbitrary boxes remain free;
this scaffold does not assert the laws Python declares failing, notably
braid naturality and scalar sliding.
-/

namespace DisCoLean.Braided

open Monoidal (Signature Ty Plumbing)
open CategoryTheory.ArrowBoundary (Hom)

variable {S : Signature} [DecidableEq S.Ob]

def Plumbing.braidWord (S : Signature) [DecidableEq S.Ob] : Plumbing S where
  Ar := BraidWord S
  category := {
    dom := BraidWord.dom
    cod := BraidWord.cod
    id X := ⟨BraidWord.id X, sorry⟩
    comp b c := ⟨BraidWord.comp b.val c.val (b.property.2.trans c.property.1.symm), sorry⟩
    tensor b c := ⟨BraidWord.tensor b.val c.val, sorry⟩
    tensorOb := Ty.tensor
    unitOb := Ty.unit
    tensorOb_assoc := sorry
    unitOb_tensor := sorry
    tensorOb_unit := sorry }
  tensorOb := rfl
  unitOb := rfl

abbrev Layer (S : Signature) [DecidableEq S.Ob] :=
  Monoidal.Layer (Plumbing.braidWord S)

namespace Layer

abbrev Component (S : Signature) [DecidableEq S.Ob] :=
  Monoidal.Layer.Component (Plumbing.braidWord S)

namespace Component

def wires (X : Ty S) : Component S := Monoidal.Layer.Component.wires X

def box (b : S.Box) : Component S := Monoidal.Layer.Component.box b

def braidWord (b : BraidWord S)
    (_nonidentity : b ≠ BraidWord.id b.dom := by typecheck) : Component S := .plumbing b

def braid (b : Braid S) : Component S := .plumbing b.val

end Component

def ofComponents (inside : List (Component S))
    (valid : Monoidal.Layer.valid inside = true := by typecheck) : Layer S :=
  Monoidal.Layer.ofComponents inside valid

end Layer

def Diagram (S : Signature) [DecidableEq S.Ob] :=
  Monoidal.Diagram (Plumbing.braidWord S)

namespace Diagram

instance monoidalCategory : ABC.MonoidalCategory (Ty S) (Diagram S) :=
  inferInstanceAs (ABC.MonoidalCategory (Ty S) (Monoidal.Diagram (Plumbing.braidWord S)))

instance setoid : Setoid (Diagram S) :=
  inferInstanceAs (Setoid (Monoidal.Diagram (Plumbing.braidWord S)))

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

def braidInverse (X Y : Ty S) :
    Hom (monoidalCategory (S := S)) (Y.tensor X) (X.tensor Y) := sorry

instance category : ABC.BraidedCategory (Ty S) (Diagram S) where
  toSpacialCategory := { toMonoidalCategory := monoidalCategory }
  braid := braid
  braid_inverse := braidInverse

/-- Changing levels packages the source boundaries with the target arrow.
The implementation will map identity plumbing to identity braid words. -/
def cast (f : Monoidal.Diagram (Plumbing.ty S)) :
    Hom (category (S := S)) f.dom f.cod := sorry

theorem cast_respects {f g : Monoidal.Diagram (Plumbing.ty S)} (h : f ≈ g) :
    (cast f).val ≈ (cast g).val := sorry

/-- Only the monoidal laws are claimed here, not all braided laws. -/
theorem monoidalLaws : ABC.MonoidalCategory.Laws (monoidalCategory (S := S)) := sorry

end Diagram

end DisCoLean.Braided
