import DisCoLean.Monoidal.Layer

/-! # The common free diagram implementation, parameterised by plumbing -/

namespace DisCoLean.Monoidal

variable {S : Signature} {P : Plumbing S}

/-- Every finite free level is a path of its normalised layers. -/
def Diagram (P : Plumbing S) := Cat.Arrow (Layer.graph P)

namespace Diagram

def dom (f : Diagram P) : Ty S := Cat.Arrow.dom f
def cod (f : Diagram P) : Ty S := Cat.Arrow.cod f
def inside (f : Diagram P) : List (Layer P) := Cat.Arrow.inside f
def id (X : Ty S) : Diagram P := Cat.Arrow.id X
def length (f : Diagram P) : Nat := f.inside.length
def box (b : S.Box) : Diagram P := Cat.Arrow.box (Layer.box b)

def plumbing (p : P.Ar) (h : p ≠ P.id (P.dom p) := by typecheck) : Diagram P :=
  Cat.Arrow.box (Layer.plumbing p h)

def comp (f g : Diagram P) (h : f.cod = g.dom := by typecheck) : Diagram P :=
  Cat.Arrow.comp (G := Layer.graph P) f g h

def boundary : CategoryTheory.ArrowBoundary (Ty S) (Diagram P) := ⟨dom, cod⟩

def whiskerLeft (X : Ty S) (f : Diagram P) :
    CategoryTheory.ArrowBoundary.Hom (boundary (P := P)) (X.tensor f.dom) (X.tensor f.cod) := sorry

def whiskerRight (f : Diagram P) (X : Ty S) :
    CategoryTheory.ArrowBoundary.Hom (boundary (P := P)) (f.dom.tensor X) (f.cod.tensor X) := sorry

/-- Python's biased tensor, with composability supplied by the two homs. -/
def tensor (f g : Diagram P) : Diagram P :=
  let first := whiskerRight f g.dom
  let second := whiskerLeft f.cod g
  comp first.val second.val (first.property.2.trans second.property.1.symm)

def foliation (f : Diagram P) : Diagram P := sorry
def toStaircases (f : Diagram P) : Diagram P := sorry

def canInterchange (f : Diagram P) (i j : Fin f.length) (left : Bool := false) :
    Bool := sorry

def interchange (f : Diagram P) (i j : Fin f.length) (left : Bool := false)
    (h : f.canInterchange i j left = true := by typecheck) : Diagram P := sorry

def steps (f : Diagram P) : List (Diagram P) := sorry

instance [DecidableEq S.Ob] [DecidableEq S.Box] : DecidableEq (Diagram P) :=
  inferInstanceAs (DecidableEq (Cat.Arrow (Layer.graph P)))

instance category : ABC.MonoidalCategory (Ty S) (Diagram P) where
  dom := dom
  cod := cod
  id X := ⟨id X, sorry⟩
  comp f g := ⟨comp f.val g.val (f.property.2.trans g.property.1.symm), sorry⟩
  tensor f g := ⟨tensor f.val g.val, sorry⟩
  tensorOb := Ty.tensor
  unitOb := Ty.unit
  tensorOb_assoc := sorry
  unitOb_tensor := sorry
  tensorOb_unit := sorry

end Diagram
end DisCoLean.Monoidal
