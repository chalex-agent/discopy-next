import DisCoLean.Braided

/-!
# `discopy.balanced`

Balanced diagrams use the same braid-word plumbing as braided diagrams.
The box signature is extended by signed atomic twists. Their naturality
is not built into the representation, matching Python's free twist boxes.
The generated ABC does not yet expose `BalancedCategory`; its inherited
braided interface and typed twist operations are specified here instead.
-/

namespace DisCoLean.Balanced

open Monoidal (Signature Ty)
open CategoryTheory.ArrowBoundary (Hom)

/-- `balanced.Twist`: an atomic endomorphism, in either direction. -/
structure Twist (S : Signature) where
  dom : Ty S
  isDagger : Bool
  atomic : dom.length = 1

namespace Twist

variable {S : Signature}

@[ext] theorem ext {t u : Twist S} (dom : t.dom = u.dom)
    (isDagger : t.isDagger = u.isDagger) : t = u := by
  cases t; cases u; cases dom; cases isDagger; rfl

instance [DecidableEq S.Ob] : DecidableEq (Twist S) := fun t u =>
  if h : t.dom = u.dom ∧ t.isDagger = u.isDagger
  then isTrue (ext h.1 h.2)
  else isFalse (by rintro rfl; exact h ⟨rfl, rfl⟩)

def ofAtom (dom : Ty S) (isDagger : Bool := false)
    (atomic : dom.length = 1 := by typecheck) : Twist S := ⟨dom, isDagger, atomic⟩

def dagger (t : Twist S) : Twist S := ⟨t.dom, !t.isDagger, t.atomic⟩

end Twist

/-- Only twists extend the supplied generator alphabet; crossings remain
plumbing and do not become a second kind of ordinary box. -/
abbrev Box (S : Signature) := S.Box ⊕ Twist S

abbrev signature (S : Signature) : Signature where
  Ob := S.Ob
  Box := Box S
  dom := fun b => match b with
    | .inl b => S.dom b
    | .inr t => t.dom.inside
  cod := fun b => match b with
    | .inl b => S.cod b
    | .inr t => t.dom.inside

variable {S : Signature} [DecidableEq S.Ob]

abbrev Layer (S : Signature) [DecidableEq S.Ob] := Braided.Layer (signature S)

def Diagram (S : Signature) [DecidableEq S.Ob] := Braided.Diagram (signature S)

namespace Diagram

instance category : ABC.BraidedCategory (Ty S) (Diagram S) :=
  inferInstanceAs (ABC.BraidedCategory (Ty (signature S)) (Braided.Diagram (signature S)))

instance setoid : Setoid (Diagram S) :=
  inferInstanceAs (Setoid (Braided.Diagram (signature S)))

def dom (f : Diagram S) : Ty S := Braided.Diagram.dom (S := signature S) f
def cod (f : Diagram S) : Ty S := Braided.Diagram.cod (S := signature S) f
def id (X : Ty S) : Diagram S := Braided.Diagram.id X
def box (b : S.Box) : Diagram S := Braided.Diagram.box (.inl b)

def comp (f g : Diagram S) (h : f.cod = g.dom := by typecheck) : Diagram S :=
  Braided.Diagram.comp f g h

def tensor (f g : Diagram S) : Diagram S := Braided.Diagram.tensor f g

def braid (X Y : Ty S) : Hom (category (S := S)) (X.tensor Y) (Y.tensor X) :=
  category.braid X Y

def braidInverse (X Y : Ty S) : Hom (category (S := S)) (Y.tensor X) (X.tensor Y) :=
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

theorem cast_respects {f g : Braided.Diagram S} (h : f ≈ g) :
    (cast f).val ≈ (cast g).val := sorry

end Diagram

end DisCoLean.Balanced
