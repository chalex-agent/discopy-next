import Mathlib.Logic.Equiv.Fin.Basic
import DisCoLean.ABC
import DisCoLean.Utils

/-!
# `discopy.python.finset`, the plumbing of the levels above `monoidal`

Reimplemented as the Python has it, then related to Mathlib where Mathlib has
the structure:

- `Function` is a list read backwards, as `finset.Function`: output `i` is a
  copy of input `inside[i]`, an arrow of the free Markov category on one
  object, so that `markov.Function` and `comarkov.Cofunction` wrap it with
  typed wires.
- `Permutation` is a `Function` that is a bijection, a subtype where the
  Python subclasses, with a coercion to `Function` for what it inherits.
- `Cospan` is a cospan of finite sets `dom → apex ← cod`, its points numbered
  in the order the legs first reach them, so that isomorphic cospans are
  equal, as `finset.Cospan` normalises them.

Every one of them is equal on the nose: its `Setoid` is equality.
-/

namespace DisCoLean.Python.FinSet

/-- `finset.Function`: the list from `range cod` to `range dom`. -/
structure Function where
  inside : List ℕ
  dom : ℕ
  bounded : inside.all (· < dom) = true
  deriving DecidableEq

namespace Function

  /-- The size of the codomain, the length of the list. -/
  def cod (f : Function) : ℕ := f.inside.length

  /-- `Function.id`: each output a copy of the input of the same index. -/
  def id (n : ℕ) : Function := ⟨List.range n, n, sorry⟩

  /-- `Function.then`, read backwards: output `i` of `f >> g` is input
  `f.inside[g.inside[i]]`, of functions that compose, where the Python raises
  `AxiomError`. -/
  def comp (f g : Function) (h : f.cod = g.dom := by typecheck) : Function :=
    ⟨g.inside.map (f.inside.getD · 0), f.dom, sorry⟩

  /-- `Function.tensor`: the disjoint union, `g` shifted past `f`. -/
  def tensor (f g : Function) : Function :=
    ⟨f.inside ++ g.inside.map (· + f.dom), f.dom + g.dom, sorry⟩

  /-- `Function.swap`. -/
  def swap (m n : ℕ) : Function :=
    ⟨(List.range n).map (· + m) ++ List.range m, m + n, sorry⟩

  /-- `Function.copy`: `n` copies of one input. -/
  def copy (n : ℕ) : Function := ⟨List.replicate n 0, 1, sorry⟩

  instance : Str Function := ⟨fun f => s!"Function({f.inside}, dom={f.dom})"⟩

  instance setoid : Setoid Function := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩

  /-- Functions are a monoidal category on the natural numbers, with typing
  proofs bundled in its homs. -/
  instance category : ABC.MonoidalCategory ℕ Function where
    dom := dom
    cod := cod
    id X := ⟨id X, sorry⟩
    comp f g := ⟨comp f.val g.val (f.property.2.trans g.property.1.symm), sorry⟩
    tensor f g := ⟨tensor f.val g.val, sorry⟩
    tensorOb := (· + ·)
    unitOb := 0
    tensorOb_assoc := Nat.add_assoc
    unitOb_tensor := Nat.zero_add
    tensorOb_unit := Nat.add_zero

  theorem laws : ABC.MonoidalCategory.Laws category := sorry

  /-- A function read backwards is a map of `Fin`s from codomain to domain:
  the hom-sets of `FintypeCat`'s opposite on the finite ordinals. -/
  def toFin (f : Function) : Fin f.cod → Fin f.dom := sorry

  theorem toFin_injective (f g : Function) (dom : f.dom = g.dom) (cod : f.cod = g.cod)
      (h : ∀ i, (f.toFin i : ℕ) = g.toFin (Fin.cast cod i)) : f = g := sorry

end Function

/-- `finset.Permutation`: a function that is a bijection, a subtype where
the Python subclasses `Function`. -/
def Permutation := {f : Function // f.cod = f.dom ∧ f.inside.Nodup}

namespace Permutation

  instance : Coe Permutation Function := ⟨Subtype.val⟩

  instance : DecidableEq Permutation := inferInstanceAs (DecidableEq (Subtype _))

  /-- `Permutation.then`: the composite of two permutations is one, a second
  name for the method the Python inherits and narrows. -/
  def comp (p q : Permutation) (h : p.1.cod = q.1.dom := by typecheck) : Permutation :=
    ⟨Function.comp p q h, sorry⟩

  theorem comp_val (p q : Permutation) (h : p.1.cod = q.1.dom) :
      (comp p q h : Function) = Function.comp p q h := rfl

  def tensor (p q : Permutation) : Permutation := ⟨Function.tensor p q, sorry⟩

  def id (n : ℕ) : Permutation := ⟨Function.id n, sorry⟩

  def swap (m n : ℕ) : Permutation := ⟨Function.swap m n, sorry⟩

  /-- A permutation is a permutation of `Fin n` in Mathlib's sense. -/
  def toPerm : Permutation ≃ Σ n, Equiv.Perm (Fin n) := sorry

end Permutation

/-- `Cospan.order`: each number of a list once, where it first occurs. -/
def Cospan.order (xs : List ℕ) : List ℕ :=
  xs.foldl (fun seen x => if x ∈ seen then seen else seen ++ [x]) []

/-- `finset.Cospan`: the point of the apex each element of the domain and of
the codomain reaches, the checks of `Cospan.__post_init__` as fields: the
points are in range, and numbered in the order the legs first reach them. -/
structure Cospan where
  left : List ℕ
  right : List ℕ
  apex : ℕ
  bounded : (left ++ right).all (· < apex) = true
  numbered : Cospan.order (left ++ right ++ List.range apex) = List.range apex
  deriving DecidableEq

namespace Cospan

  def dom (c : Cospan) : ℕ := c.left.length
  def cod (c : Cospan) : ℕ := c.right.length

  /-- `Cospan(left, right, apex)`: the points renumbered as
  `Cospan.__post_init__` renumbers them, so that two isomorphic cospans are
  equal, of legs in range, where the Python raises `ValueError`. -/
  def ofLegs (left right : List ℕ) (apex : ℕ)
      (h : (left ++ right).all (· < apex) = true := by typecheck) : Cospan := sorry

  /-- `Cospan.then`: the pushout, glueing `c.right` to `d.left`, of cospans
  that compose, where the Python raises `AxiomError`. -/
  def comp (c d : Cospan) (h : c.cod = d.dom := by typecheck) : Cospan := sorry

  /-- `Cospan.tensor`: the disjoint union. -/
  def tensor (c d : Cospan) : Cospan :=
    ⟨c.left ++ d.left.map (· + c.apex), c.right ++ d.right.map (· + c.apex),
      c.apex + d.apex, sorry, sorry⟩

  def id (n : ℕ) : Cospan := ⟨List.range n, List.range n, n, sorry, sorry⟩

  instance setoid : Setoid Cospan := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩

  /-- A function is a cospan with the identity on its domain as left leg,
  the inclusion `markov ↪ frobenius` of plumbings. -/
  def ofFunction (f : Function) : Cospan := ofLegs (List.range f.dom) f.inside f.dom sorry

  /-- Its points are already numbered in order: the domain reaches each of
  them first, in order. -/
  theorem ofFunction_left (f : Function) : (ofFunction f).left = List.range f.dom := sorry

end Cospan

end DisCoLean.Python.FinSet
