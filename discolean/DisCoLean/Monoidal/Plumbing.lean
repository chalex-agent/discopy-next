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
  /-- Wires on the left of a plumbing arrow that is not wires leave it so:
  a layer of plumbing whiskers into a layer, which Python would drop. -/
  whiskerLeft_ne_id : ∀ (X : Ty S) (p : Ar), p ≠ (category.id (category.dom p)).val →
    (category.tensor (category.id X) ⟨p, rfl, rfl⟩).val ≠
      (category.id (category.dom (category.tensor (category.id X) ⟨p, rfl, rfl⟩).val)).val
  /-- The same, with the wires on the right. -/
  whiskerRight_ne_id : ∀ (X : Ty S) (p : Ar), p ≠ (category.id (category.dom p)).val →
    (category.tensor ⟨p, rfl, rfl⟩ (category.id X)).val ≠
      (category.id (category.dom (category.tensor ⟨p, rfl, rfl⟩ (category.id X)).val)).val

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
    comp f g := ⟨f.val, f.property.1, f.property.2.trans (g.property.1.symm.trans g.property.2)⟩
    tensor {A B C D} f g := ⟨Ty.tensor f.val g.val, by
      change Ty.tensor f.val g.val = _ ∧ Ty.tensor f.val g.val = _
      have hf : f.val = A ∧ f.val = B := f.property
      have hg : g.val = C ∧ g.val = D := g.property
      exact ⟨by rw [hf.1, hg.1], by rw [hf.2, hg.2]⟩⟩
    tensorOb := Ty.tensor
    unitOb := Ty.unit
    tensorOb_assoc := Ty.tensor_assoc
    unitOb_tensor := Ty.unit_tensor
    tensorOb_unit := Ty.tensor_unit }
  tensorOb := rfl
  unitOb := rfl
  whiskerLeft_ne_id _ _ h := absurd rfl h
  whiskerRight_ne_id _ _ h := absurd rfl h

variable {P : Plumbing S}

@[simp] theorem Plumbing.dom_id (X : Ty S) : P.dom (P.id X) = X := (P.category.id X).property.1
@[simp] theorem Plumbing.cod_id (X : Ty S) : P.cod (P.id X) = X := (P.category.id X).property.2

theorem Plumbing.dom_tensor {A B C D : Ty S}
    (f : CategoryTheory.ArrowBoundary.Hom P.category.toArrowBoundary A B)
    (g : CategoryTheory.ArrowBoundary.Hom P.category.toArrowBoundary C D) :
    P.dom (P.category.tensor f g).val = A.tensor C := by
  simpa only [P.tensorOb] using (P.category.tensor f g).property.1

theorem Plumbing.cod_tensor {A B C D : Ty S}
    (f : CategoryTheory.ArrowBoundary.Hom P.category.toArrowBoundary A B)
    (g : CategoryTheory.ArrowBoundary.Hom P.category.toArrowBoundary C D) :
    P.cod (P.category.tensor f g).val = B.tensor D := by
  simpa only [P.tensorOb] using (P.category.tensor f g).property.2

/-- Plumbing whose every arrow is wires, as `Plumbing.ty`: the items of a
layer are then its boxes. Interchange is undone by another interchange only
then: a box with no input interchanged below a permutation widens it, and
the wider permutation does not interchange back, in Python as here. -/
class Plumbing.Discrete (P : Plumbing S) : Prop where
  eq_id (p : P.Ar) : p = P.id (P.dom p)

instance [DecidableEq S.Ob] : (Plumbing.ty S).Discrete := ⟨fun _ => rfl⟩

structure Plumbing.Map (P Q : Plumbing S) where
  map : (p : P.Ar) → CategoryTheory.ArrowBoundary.Hom Q.category
    (P.dom p) (P.cod p)

end DisCoLean.Monoidal
