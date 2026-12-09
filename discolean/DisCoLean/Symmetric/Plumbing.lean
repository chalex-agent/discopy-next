import DisCoLean.Braided.BraidWord

namespace DisCoLean.Symmetric

open Monoidal (Signature Ty Plumbing)
open Python
variable {S : Signature} [DecidableEq S.Ob]

/-- A finite permutation together with its typed input wires. -/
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

  def ofList (dom : Ty S) (indices : List Nat)
      (permutation : indices.length = dom.length ∧ indices.Nodup
        ∧ indices.all (· < dom.length) = true := by typecheck) : Permutation S :=
    ⟨⟨⟨indices, dom.length, permutation.2.2⟩, permutation.1, permutation.2.1⟩, dom, rfl⟩

  /-- Python's convention: output i is input perm[i]. -/
  def cod (p : Permutation S) : Ty S :=
    Ty.ofList ((p.perm : FinSet.Function).inside.filterMap (p.dom.inside[·]?))

  def id (X : Ty S) : Permutation S := ⟨FinSet.Permutation.id X.length, X, sorry⟩

  def comp (p q : Permutation S) (h : p.cod = q.dom := by typecheck) : Permutation S :=
    ⟨p.perm.comp q.perm sorry, p.dom, sorry⟩

  def tensor (p q : Permutation S) : Permutation S :=
    ⟨p.perm.tensor q.perm, p.dom.tensor q.dom, sorry⟩

  def swap (X Y : Ty S) : Permutation S :=
    ⟨FinSet.Permutation.swap X.length Y.length, X.tensor Y, sorry⟩

  def ofBraidWord (b : Braided.BraidWord S) : Permutation S :=
    ⟨b.permutation, b.dom, sorry⟩

end Permutation

def Swap (S : Signature) :=
  {p : Permutation S // p.dom.length = 2 ∧ (p.perm : FinSet.Function).inside = [1, 0]}

namespace Swap

  instance : Coe (Swap S) (Permutation S) := ⟨Subtype.val⟩

  def ofAtoms (left right : Ty S)
      (_left_atomic : left.length = 1 := by typecheck)
      (_right_atomic : right.length = 1 := by typecheck) : Swap S :=
    ⟨Permutation.swap left right, sorry⟩

end Swap

abbrev Braid (S : Signature) := Swap S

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
  whiskerLeft_ne_id := sorry
  whiskerRight_ne_id := sorry

/-- Permutations are strict, as `Permutation.tensor` concatenates; not proved. -/
instance : (Plumbing.permutation S).Strict := ⟨sorry, sorry⟩

def Plumbing.ofTy : (Plumbing.ty S).Map (Plumbing.permutation S) where
  map X := ⟨Permutation.id X, sorry⟩

end DisCoLean.Symmetric
