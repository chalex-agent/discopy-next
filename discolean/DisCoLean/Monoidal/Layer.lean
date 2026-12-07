import Mathlib.Data.List.Chain
import DisCoLean.Monoidal.Plumbing

namespace DisCoLean.Monoidal

variable {S : Signature} {P : Plumbing S}

inductive Layer.Component (P : Plumbing S)
  | plumbing (p : P.Ar)
  | box (b : S.Box)

namespace Layer

def Component.wires (X : Ty S) : Component P := .plumbing (P.id X)

def Component.isBox : Component P → Bool
  | .box _ => true
  | .plumbing _ => false

def Component.isEmpty : Component P → Bool
  | .plumbing p => p = P.id Ty.unit
  | .box _ => false

def valid (inside : List (Component P)) : Bool :=
  inside.all (!·.isEmpty)
    && (inside.zip inside.tail).all (fun (a, b) => a.isBox || b.isBox)
    && (inside.any Component.isBox || match inside with
      | [.plumbing p] => decide (p ≠ P.id (P.dom p))
      | _ => false)

end Layer

/-- Python's normalised layer: no empty or adjacent plumbing, and a box
or a single nonidentity plumbing. These are invariant fields, not flags. -/
structure Layer (P : Plumbing S) where
  inside : List (Layer.Component P)
  nonempty : inside.all (!·.isEmpty) = true
  separated : inside.IsChain (fun a b => a.isBox ∨ b.isBox)
  hasBox : inside.any Layer.Component.isBox = true
    ∨ ∃ p, inside = [.plumbing p] ∧ p ≠ P.id (P.dom p)

namespace Layer

def ofComponents (inside : List (Component P))
    (_valid : valid inside = true := by typecheck) : Layer P :=
  ⟨inside, sorry, sorry, sorry⟩

def box (b : S.Box) : Layer P :=
  ⟨[.box b], rfl, List.isChain_singleton _, .inl rfl⟩

def plumbing (p : P.Ar) (_nonidentity : p ≠ P.id (P.dom p) := by typecheck) : Layer P :=
  ⟨[.plumbing p], sorry, List.isChain_singleton _, .inr ⟨p, rfl, _nonidentity⟩⟩

def Component.dom : Component P → Ty S
  | .plumbing p => P.dom p
  | .box b => Ty.ofList (S.dom b)

def Component.cod : Component P → Ty S
  | .plumbing p => P.cod p
  | .box b => Ty.ofList (S.cod b)

def dom (l : Layer P) : Ty S := l.inside.foldr (Ty.tensor ·.dom ·) Ty.unit
def cod (l : Layer P) : Ty S := l.inside.foldr (Ty.tensor ·.cod ·) Ty.unit

def boundary : CategoryTheory.ArrowBoundary (Ty S) (Layer P) := ⟨dom, cod⟩

/-- Whiskering bundles the boundary witnesses with the resulting layer. -/
def whiskerLeft (X : Ty S) (l : Layer P) :
    CategoryTheory.ArrowBoundary.Hom (boundary (P := P)) (X.tensor l.dom) (X.tensor l.cod) := sorry

def whiskerRight (l : Layer P) (X : Ty S) :
    CategoryTheory.ArrowBoundary.Hom (boundary (P := P)) (l.dom.tensor X) (l.cod.tensor X) := sorry

instance [DecidableEq S.Ob] [DecidableEq S.Box] : DecidableEq (Layer P) := sorry

abbrev graph (P : Plumbing S) : Cat.Graph := ⟨Ty S, Layer P, dom, cod⟩

end Layer
end DisCoLean.Monoidal
