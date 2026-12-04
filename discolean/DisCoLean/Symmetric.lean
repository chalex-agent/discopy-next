import DisCoLean.Monoidal.Diagram
import DisCoLean.Python.FinSet

/-!
# `discopy.symmetric`, monoidal diagrams with permutations as plumbing

`symmetric.Diagram` is `monoidal.Diagram` with `Layer.plumbing` the
permutations, `symmetric.Permutation`: a `FinSet.Permutation` with the types
of its wires. A `Swap` is one of them. Composition, tensor and whiskering are
those of `Monoidal.Diagram`, taken with `inferInstanceAs` as the Python
inherits them; what the level adds is its `Setoid`, equality up to the
hypergraph, as `symmetric.Equation.up_to` compares, and the cast of a
monoidal diagram, along the inclusion of types into permutations.
-/

namespace DisCoLean.Symmetric

open DisCoLean.Monoidal (Signature Ty Plumbing)
open DisCoLean.Python

variable {S : Signature} [DecidableEq S.Ob]

/-- `symmetric.Permutation`: a permutation of the wires of its domain. -/
structure Permutation (S : Signature) where
  perm : FinSet.Permutation
  dom : Ty S
  size : (perm : FinSet.Function).dom = dom.length

instance : DecidableEq (Permutation S) := sorry

namespace Permutation

/-- Output `i` is the wire `perm.inside[i]` of the domain. -/
def cod (p : Permutation S) : Ty S :=
  Ty.ofList ((p.perm : FinSet.Function).inside.filterMap (p.dom.inside[·]?))

def id (X : Ty S) : Permutation S := ⟨FinSet.Permutation.id X.length, X, sorry⟩

/-- `Permutation.then`, of permutations that compose, where the Python
raises `AxiomError`. -/
def comp (p q : Permutation S) (h : p.cod = q.dom := by typecheck) : Permutation S :=
  ⟨p.perm.comp q.perm sorry, p.dom, sorry⟩

def tensor (p q : Permutation S) : Permutation S :=
  ⟨p.perm.tensor q.perm, p.dom.tensor q.dom, sorry⟩

/-- `Swap(X, Y)`. -/
def swap (X Y : Ty S) : Permutation S :=
  ⟨FinSet.Permutation.swap X.length Y.length, X.tensor Y, sorry⟩

end Permutation

/-- The plumbing of `symmetric`. -/
def Plumbing.permutation (S : Signature) [DecidableEq S.Ob] : Plumbing S where
  Ar := Permutation S
  category := {
    dom := Permutation.dom
    cod := Permutation.cod
    id X := ⟨Permutation.id X, sorry⟩
    comp p q := ⟨Permutation.comp p.val q.val (p.property.2.trans q.property.1.symm), sorry⟩
    tensor p q := ⟨Permutation.tensor p.val q.val, sorry⟩
    tensorOb := Ty.tensor
    unitOb := Ty.unit
    tensorOb_assoc := sorry
    unitOb_tensor := sorry
    tensorOb_unit := sorry }
  tensorOb := rfl
  unitOb := rfl

/-- A type is the identity permutation on it: the plumbing of `monoidal` in
that of `symmetric`. -/
def Plumbing.ofTy : (Plumbing.ty S).Map (Plumbing.permutation S) where
  map X := ⟨Permutation.id X, sorry⟩

/-- `symmetric.Diagram`. -/
def Diagram (S : Signature) [DecidableEq S.Ob] := Monoidal.Diagram (Plumbing.permutation S)

namespace Diagram

instance category : ABC.MonoidalCategory (Ty S) (Diagram S) :=
  inferInstanceAs (ABC.MonoidalCategory (Ty S) (Monoidal.Diagram (Plumbing.permutation S)))

def box (b : S.Box) : Diagram S := Monoidal.Diagram.box b

def dom (f : Diagram S) : Ty S := Monoidal.Diagram.dom f
def cod (f : Diagram S) : Ty S := Monoidal.Diagram.cod f

/-- Inherited from `Monoidal.Diagram`, at the type of this level, so that
`≈` on the result is the `Setoid` of `symmetric`. -/
def comp (f g : Diagram S) (h : f.cod = g.dom := by typecheck) : Diagram S :=
  Monoidal.Diagram.comp f g h

def id (X : Ty S) : Diagram S := Monoidal.Diagram.id X

/-- A swap of two non-empty types permutes their wires. -/
theorem swap_ne_id {X Y : Ty S} (h : X.length ≠ 0 ∧ Y.length ≠ 0) :
    Permutation.swap X Y ≠ Permutation.id (X.tensor Y) := sorry

/-- `Diagram.swap`, the hexagon of `Swap`s: the identity when a side is
empty, as the Python returns it, and one layer of plumbing otherwise. -/
def swap (X Y : Ty S) : Diagram S :=
  if h : X.length ≠ 0 ∧ Y.length ≠ 0 then
    Monoidal.Diagram.plumbing (Permutation.swap X Y) (swap_ne_id h)
  else id (X.tensor Y)

/-- `Diagram.cast` from `monoidal`: each type of a layer an identity
permutation. -/
def cast (f : Monoidal.Diagram (Plumbing.ty S)) : Diagram S := sorry

theorem cast_dom (f : Monoidal.Diagram (Plumbing.ty S)) : (cast f).dom = f.dom := sorry
theorem cast_cod (f : Monoidal.Diagram (Plumbing.ty S)) : (cast f).cod = f.cod := sorry

theorem cast_comp (f g : Monoidal.Diagram (Plumbing.ty S)) (h : f.cod = g.dom) :
    cast (f.comp g h) = (cast f).comp (cast g) (by rw [cast_cod, cast_dom]; exact h) :=
  sorry

/-- The diagrams one step away: an interchanger, the composition of two
adjacent permutations, or a box slid through a permutation. -/
def steps (f : Diagram S) : List (Diagram S) := sorry

/-- The structure of `symmetric`: equal up to the hypergraph, i.e. up to
interchange, permutations and their naturality. -/
instance setoid : Setoid (Diagram S) :=
  ⟨Relation.EqvGen (fun f g => g ∈ steps f), sorry⟩

/-- Interchangeable monoidal diagrams cast to equivalent symmetric ones. -/
theorem cast_respects {f g : Monoidal.Diagram (Plumbing.ty S)} (h : f ≈ g) :
    cast f ≈ cast g := sorry

/-- `Equation.__bool__` of `symmetric`: compares the hypergraphs, decidable
since a hypergraph has finitely many isomorphisms. -/
instance [DecidableEq S.Box] : DecidableRel (α := Diagram S) (· ≈ ·) := sorry

theorem laws : ABC.MonoidalCategory.Laws (category (S := S)) := sorry

/-- The symmetry is involutive and natural, up to the hypergraph. -/
theorem swap_dom (X Y : Ty S) : (swap X Y).dom = X.tensor Y := sorry
theorem swap_cod (X Y : Ty S) : (swap X Y).cod = Y.tensor X := sorry

theorem swap_swap (X Y : Ty S) :
    (swap X Y).comp (swap Y X) (by rw [swap_cod, swap_dom]) ≈ id (X.tensor Y) := sorry

end Diagram

end DisCoLean.Symmetric
