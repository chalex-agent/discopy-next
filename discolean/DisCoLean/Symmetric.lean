import DisCoLean.Balanced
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
open CategoryTheory.ArrowBoundary (Hom)

variable {S : Signature} [DecidableEq S.Ob]

/-- `symmetric.Permutation`: a permutation of the wires of its domain. -/
structure Permutation (S : Signature) where
  perm : FinSet.Permutation
  dom : Ty S
  size : (perm : FinSet.Function).dom = dom.length

namespace Permutation

omit [DecidableEq S.Ob] in
@[ext] theorem ext {p q : Permutation S} (perm : p.perm = q.perm)
    (dom : p.dom = q.dom) : p = q := by
  cases p; cases q; cases perm; cases dom; rfl

instance : DecidableEq (Permutation S) := fun p q =>
  if h : p.perm = q.perm ∧ p.dom = q.dom
  then isTrue (ext h.1 h.2)
  else isFalse (by rintro rfl; exact h ⟨rfl, rfl⟩)

/-- The constructor's finite permutation check, with Python's convention
that output `i` comes from input `indices[i]`. No quotient is taken. -/
def ofList (dom : Ty S) (indices : List Nat)
    (permutation : indices.length = dom.length ∧ indices.Nodup
      ∧ indices.all (· < dom.length) = true := by typecheck) :
    Permutation S :=
  ⟨⟨⟨indices, dom.length, permutation.2.2⟩, permutation.1, permutation.2.1⟩, dom, rfl⟩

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

/-- Forget signs and pure braiding, retaining only the wire permutation. -/
def ofBraidWord (b : Braided.BraidWord S) : Permutation S :=
  ⟨b.permutation, b.dom, sorry⟩

end Permutation

/-- `symmetric.Swap`: a permutation of two atomic wires with indices
`[1, 0]`, a subtype of permutations rather than an extra layer generator. -/
def Swap (S : Signature) :=
  {p : Permutation S // p.dom.length = 2 ∧ (p.perm : FinSet.Function).inside = [1, 0]}

namespace Swap

instance : Coe (Swap S) (Permutation S) := ⟨Subtype.val⟩

/-- Atomicity checks of `Swap.__init__`. Swapping arbitrary blocks is
`Permutation.swap`, not a constructor of atomic swaps. -/
def ofAtoms (left right : Ty S)
    (_left_atomic : left.length = 1 := by typecheck)
    (_right_atomic : right.length = 1 := by typecheck) : Swap S :=
  ⟨Permutation.swap left right, sorry⟩

end Swap

/-- Python resolves the inherited atomic braid constructor to `Swap`. -/
abbrev Braid (S : Signature) := Swap S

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

/-- The concrete symmetric layer signature: generating boxes, identity
wires, and finite permutations. It reuses all monoidal layer invariants. -/
abbrev Layer (S : Signature) [DecidableEq S.Ob] :=
  Monoidal.Layer (Plumbing.permutation S)

namespace Layer

abbrev Component (S : Signature) [DecidableEq S.Ob] :=
  Monoidal.Layer.Component (Plumbing.permutation S)

namespace Component

/-- Identity plumbing has the same representation as wires, including
when it is obtained from an identity permutation. -/
def wires (X : Ty S) : Component S := Monoidal.Layer.Component.wires X

def box (b : S.Box) : Component S := Monoidal.Layer.Component.box b

/-- Only a non-identity permutation occupies a permutation slot. -/
def permutation (p : Permutation S)
    (_nonidentity : p ≠ Permutation.id p.dom := by typecheck) : Component S :=
  .plumbing p

def swap (s : Swap S) : Component S := .plumbing s.val

end Component

/-- The concrete signature uses the shared constructor, with no factory
resolution and no separate copy of the layer checks. -/
def ofComponents (inside : List (Component S))
    (valid : Monoidal.Layer.valid inside = true := by typecheck) : Layer S :=
  Monoidal.Layer.ofComponents inside valid

end Layer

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

/-- An identity permutation is the empty diagram; every other permutation
is a single plumbing layer. Identity on repeated wire types is still
determined by its indices, not merely by its domain and codomain. -/
def permutation (p : Permutation S) : Diagram S :=
  if h : p = Permutation.id p.dom then id p.dom
  else Monoidal.Diagram.plumbing p h

/-- A swap of two non-empty types permutes their wires. -/
theorem swap_ne_id {X Y : Ty S} (h : X.length ≠ 0 ∧ Y.length ≠ 0) :
    Permutation.swap X Y ≠ Permutation.id (X.tensor Y) := sorry

/-- `Diagram.swap`, the hexagon of `Swap`s: the identity when a side is
empty, as the Python returns it, and one layer of plumbing otherwise. -/
def swap (X Y : Ty S) : Diagram S :=
  if h : X.length ≠ 0 ∧ Y.length ≠ 0 then
    Monoidal.Diagram.plumbing (Permutation.swap X Y) (swap_ne_id h)
  else id (X.tensor Y)

/-- At the symmetric level, the inherited braid is the swap. -/
def braid (X Y : Ty S) : Hom (category (S := S)) (X.tensor Y) (Y.tensor X) :=
  ⟨swap X Y, sorry⟩

/-- A symmetric twist is the identity, not a primitive generator. -/
def twist (X : Ty S) : Hom (category (S := S)) X X := ⟨id X, sorry⟩

instance braidedCategory : ABC.BraidedCategory (Ty S) (Diagram S) where
  toSpacialCategory := { toMonoidalCategory := category }
  braid := braid
  braid_inverse X Y := ⟨swap Y X, sorry⟩

/-- Interpret braid plumbing as permutations while retaining generators.
The boundary proofs are bundled, not separate domain/codomain axioms. -/
def fromBraided (f : Braided.Diagram S) : Hom (category (S := S)) f.dom f.cod := sorry

/-- Interpret balanced diagrams by forgetting crossing signs and mapping
every signed atomic twist to the identity. This map is not faithful. -/
def fromBalanced (f : Balanced.Diagram S) : Hom (category (S := S)) f.dom f.cod := sorry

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

theorem fromBraided_respects {f g : Braided.Diagram S} (h : f ≈ g) :
    (fromBraided f).val ≈ (fromBraided g).val := sorry

theorem fromBalanced_respects {f g : Balanced.Diagram S} (h : f ≈ g) :
    (fromBalanced f).val ≈ (fromBalanced g).val := sorry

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
