import DisCoLean.Monoidal.Ty

namespace DisCoLean.Monoidal

variable {S : Signature}

/-- Structure absorbed by a level: identities, braids, permutations, etc.
Its operations have typed homs, and its object operations are those of Ty. -/
structure Plumbing (S : Signature) where
  Ar : Type
  [deq : DecidableEq Ar]
  category : ABC.MonoidalCategory (Ty S) Ar
  tensorOb : category.tensorOb = Ty.tensor
  unitOb : category.unitOb = Ty.unit

attribute [instance] Plumbing.deq

abbrev Plumbing.dom (P : Plumbing S) := P.category.dom
abbrev Plumbing.cod (P : Plumbing S) := P.category.cod

def Plumbing.id (P : Plumbing S) (X : Ty S) : P.Ar := (P.category.id X).val

/-- The identity-only plumbing used by monoidal diagrams. -/
def Plumbing.ty (S : Signature) [DecidableEq S.Ob] : Plumbing S where
  Ar := Ty S
  category := {
    dom := _root_.id
    cod := _root_.id
    id X := ⟨X, rfl, rfl⟩
    comp f g := ⟨f.val, sorry⟩
    tensor f g := ⟨Ty.tensor f.val g.val, sorry⟩
    tensorOb := Ty.tensor
    unitOb := Ty.unit
    tensorOb_assoc := sorry
    unitOb_tensor := sorry
    tensorOb_unit := sorry }
  tensorOb := rfl
  unitOb := rfl

structure Plumbing.Map (P Q : Plumbing S) where
  map : (p : P.Ar) → CategoryTheory.ArrowBoundary.Hom Q.category
    (P.dom p) (P.cod p)

end DisCoLean.Monoidal
