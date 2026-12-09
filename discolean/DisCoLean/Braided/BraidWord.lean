import DisCoLean.Mathlib.GroupTheory.Braid.NormalForm
import DisCoLean.Monoidal.Diagram
import DisCoLean.Python.FinSet

/-!
# `braided.BraidWord`

The stored data are the Garside power and simple permutation factors, not
an Artin word modulo a relation. The general normalisation algorithm and
operations that need it are computational stubs in this scaffold.
-/

namespace DisCoLean.Braided

open Monoidal (Signature Ty)
open Python

/-- Typed braid plumbing in canonical Garside coordinates. -/
structure BraidWord (S : Signature) where
  dom : Ty S
  power : Int
  factors : List FinSet.Permutation
  normal : _root_.Braid.isLeftNormalForm dom.length power
    (factors.map (fun p => (p : FinSet.Function).inside)) = true

namespace BraidWord

  variable {S : Signature}

  @[ext] theorem ext {b c : BraidWord S} (dom : b.dom = c.dom)
      (power : b.power = c.power) (factors : b.factors = c.factors) : b = c := by
    cases b; cases c; cases dom; cases power; cases factors; rfl

  instance [DecidableEq S.Ob] : DecidableEq (BraidWord S) := fun b c =>
    if h : b.dom = c.dom ∧ b.power = c.power ∧ b.factors = c.factors
    then isTrue (ext h.1 h.2.1 h.2.2)
    else isFalse (by rintro rfl; exact h ⟨rfl, rfl, rfl⟩)

  instance setoid : Setoid (BraidWord S) := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩

  /-- Construct from already normal coordinates, with the constructor checks
  as a proof parameter rather than unchecked data. -/
  def ofNormal (dom : Ty S) (power : Int) (factors : List FinSet.Permutation)
      (normal : _root_.Braid.isLeftNormalForm dom.length power
        (factors.map (fun p => (p : FinSet.Function).inside)) = true := by typecheck) :
      BraidWord S := ⟨dom, power, factors, normal⟩

  def id (X : Ty S) : BraidWord S := ⟨X, 0, [], sorry⟩

  /-- Forget crossing signs, using Python's output-to-input convention. -/
  def permutation (b : BraidWord S) : FinSet.Permutation :=
    let start := if b.power % 2 = 0 then List.range b.dom.length
      else (List.range b.dom.length).reverse
    let indices := b.factors.foldl
      (fun p q => (q : FinSet.Function).inside.map (p.getD · 0)) start
    ⟨⟨indices, b.dom.length, sorry⟩, sorry⟩

  def cod (b : BraidWord S) : Ty S :=
    Ty.ofList ((b.permutation : FinSet.Function).inside.filterMap (b.dom.inside[·]?))

  def isIdentity (b : BraidWord S) : Bool := b.power == 0 && b.factors.isEmpty

  /-- Artin letters are nonzero and their absolute value is below the number
  of strands. Signs specify over- and under-crossings. -/
  def validWord (n : Nat) (word : List Int) : Bool :=
    word.all (fun i => decide (0 < i.natAbs ∧ i.natAbs < n))

  /-- `BraidWord(dom, word)`: Garside normalisation, not yet implemented. -/
  def ofWord (dom : Ty S) (word : List Int)
      (_valid : validWord dom.length word = true := by typecheck) : BraidWord S := sorry

  /-- The two-strand half twist is an atomic crossing in either direction. -/
  def ofAtoms (left right : Ty S) (is_dagger : Bool := false)
      (_left_atomic : left.length = 1 := by typecheck)
      (_right_atomic : right.length = 1 := by typecheck) : BraidWord S :=
    ⟨left.tensor right, if is_dagger then -1 else 1, [], sorry⟩

  def compose (b c : BraidWord S) (_composable : b.cod = c.dom := by typecheck) :
      BraidWord S := sorry

  def tensor (b c : BraidWord S) : BraidWord S := sorry

  def dagger (b : BraidWord S) : BraidWord S := sorry

end BraidWord

/-- An atomic signed crossing, as a subtype of braid plumbing. -/
def Braid (S : Signature) := {b : BraidWord S //
  b.dom.length = 2 ∧ b.factors = [] ∧ (b.power = 1 ∨ b.power = -1)}

namespace Braid

variable {S : Signature}

instance : Coe (Braid S) (BraidWord S) := ⟨Subtype.val⟩

def ofAtoms (left right : Ty S) (is_dagger : Bool := false)
    (left_atomic : left.length = 1 := by typecheck)
    (right_atomic : right.length = 1 := by typecheck) : Braid S :=
  ⟨BraidWord.ofAtoms left right is_dagger left_atomic right_atomic, sorry⟩

end Braid

end DisCoLean.Braided
