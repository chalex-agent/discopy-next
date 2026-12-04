import DisCoLean.Symmetric

/-! Compile-time checks of the public raw-arrow / typed-hom interface. -/

open DisCoLean.ABC
open CategoryTheory.ArrowBoundary (Hom)

universe u v

section Category

variable {C0 : Type u} {C1 : Type v}
  (C : Category (C0 := C0) (C1 := C1)) (A B D : C0)

example : C.Ar = C1 := rfl

example : Hom C A B = {f : C1 // C.dom f = A ∧ C.cod f = B} := rfl

example [Setoid C1] (f g : Hom C A B) : (f ≈ g) ↔ f.val ≈ g.val := Iff.rfl

example (f : Hom C A B) (g : Hom C B D) : Hom C A D := C.comp f g

-- Raw programs supply their typing evidence only at the operation boundary.
example (f g : C1) (h : C.cod f = C.dom g) : Hom C (C.dom f) (C.cod g) :=
  C.comp ⟨f, rfl, rfl⟩ ⟨g, h.symm, rfl⟩

variable (f : Hom C A B) (g : Hom C B D)

#check_failure C.comp f.val g.val
#check_failure C.comp g f

example {A' B' : C0} (dom : A = A') (cod : B = B') :
    (f.cast dom cod).val = f.val := rfl

end Category

section Monoidal

variable {C0 : Type u} {C1 : Type v}
  (C : MonoidalCategory (C0 := C0) (C1 := C1))
  (A B D E : C0) (f : Hom C A B) (g : Hom C D E)

example : Hom C (C.tensorOb A D) (C.tensorOb B E) := C.tensor f g

-- The parent uses exactly the same underlying arrows and boundary witnesses.
example : Hom C.toCategory A B := f

example : Hom C A B := C.toCategory.comp (C.id A) f

end Monoidal

namespace Evaluation

-- Noncommuting functions distinguish diagrammatic order from its reverse.
instance functions : Category Unit (Nat → Nat) where
  dom _ := ()
  cod _ := ()
  id _ := ⟨id, rfl, rfl⟩
  comp f g := ⟨g.val ∘ f.val, rfl, rfl⟩

abbrev graph : DisCoLean.Cat.Graph :=
  ⟨Nat, Bool, (fun b => if b then 2 else 1), (fun b => if b then 3 else 2)⟩

def evaluation : DisCoLean.Cat.Functor graph Unit (Nat → Nat) where
  ob _ := ()
  ar b := ⟨(if b then (· + 3) else (· * 2)), rfl, rfl⟩

def path : DisCoLean.Cat.Arrow graph :=
  ⟨1, [false, true], by decide⟩

example : (evaluation.map path).val 5 = 13 := by decide

example : (evaluation.map (DisCoLean.Cat.Arrow.id (G := graph) 7)).val 5 = 5 := rfl

instance scalars : MonoidalCategory Unit Nat where
  dom _ := ()
  cod _ := ()
  id _ := ⟨0, rfl, rfl⟩
  comp f g := ⟨f.val + g.val, rfl, rfl⟩
  tensorOb _ _ := ()
  unitOb := ()
  tensor f g := ⟨f.val + g.val, rfl, rfl⟩
  tensorOb_assoc _ _ _ := rfl
  unitOb_tensor _ := rfl
  tensorOb_unit _ := rfl

abbrev signature : DisCoLean.Monoidal.Signature :=
  ⟨Unit, Bool, fun _ => [()], fun _ => [()]⟩

def scalarEvaluation : DisCoLean.Monoidal.Functor signature Unit Nat where
  ob _ := ()
  ar b := ⟨(if b then 5 else 2), rfl, rfl⟩

def parallel : DisCoLean.Monoidal.Diagram (DisCoLean.Monoidal.Plumbing.ty signature) :=
  DisCoLean.Cat.Arrow.box ⟨[.box false, .box true], rfl, by decide, .inl rfl⟩

example : (scalarEvaluation.map parallel).val = 7 := by decide

example : (scalarEvaluation.map (DisCoLean.Monoidal.Diagram.id
    (DisCoLean.Monoidal.Ty.ofList (S := signature) [()]))).val = 0 := rfl

-- The inherited evaluator accepts any plumbing, with a typed interpretation.
example {S : DisCoLean.Monoidal.Signature} {P : DisCoLean.Monoidal.Plumbing S}
    {Ob Ar : Type} [C : MonoidalCategory Ob Ar]
    (F : DisCoLean.Monoidal.Functor S Ob Ar)
    (plumbing : (p : P.Ar) → Hom C (F.mapTy (P.dom p)) (F.mapTy (P.cod p)))
    (f : DisCoLean.Monoidal.Diagram P) :
    Hom C (F.mapTy f.dom) (F.mapTy f.cod) := F.mapWith plumbing f

end Evaluation

namespace LayerSignatures

open DisCoLean.Monoidal

abbrev signature : Signature := ⟨Nat, Nat,
  (fun b => if b = 0 then [] else if b = 1 then [1] else [2, 3]),
  (fun b => if b = 0 then [] else if b = 1 then [2, 3] else [1])⟩

def X : Ty signature := Ty.ofList [1]
def Y : Ty signature := Ty.ofList [2]
def Z : Ty signature := Ty.ofList [3]

def monoidal : Layer (Plumbing.ty signature) :=
  Layer.ofComponents [.wires X, .box 1, .box 2, .wires Z]

example : monoidal.dom.inside = [1, 1, 2, 3, 3] := by decide
example : monoidal.cod.inside = [1, 2, 3, 1, 3] := by decide

-- Scalars are boxes even though they have no input or output wires.
example : Layer.valid (P := Plumbing.ty signature) [.box 0] = true := rfl

-- These words need normalisation or contain no layer at all.
#check_failure Layer.ofComponents (P := Plumbing.ty signature) []
#check_failure Layer.ofComponents (P := Plumbing.ty signature) [.wires X]
#check_failure Layer.ofComponents (P := Plumbing.ty signature) [.wires Ty.unit, .box 1]
#check_failure Layer.ofComponents (P := Plumbing.ty signature) [.wires X, .wires Y, .box 1]

open DisCoLean.Symmetric (Permutation Swap)

def cycle : Permutation signature := Permutation.ofList (Ty.ofList [1, 2, 3]) [2, 0, 1]

-- Asymmetric indices distinguish output-to-input from its inverse.
example : cycle.cod.inside = [3, 1, 2] := by decide

def symmetric : DisCoLean.Symmetric.Layer signature :=
  DisCoLean.Symmetric.Layer.ofComponents [
    .wires X, .box 1, DisCoLean.Symmetric.Layer.Component.permutation cycle]

example : symmetric.dom.inside = [1, 1, 1, 2, 3] := by decide
example : symmetric.cod.inside = [1, 2, 3, 3, 1, 2] := by decide

def purePermutation : DisCoLean.Symmetric.Layer signature :=
  DisCoLean.Symmetric.Layer.ofComponents [
    DisCoLean.Symmetric.Layer.Component.permutation cycle]

example : purePermutation.cod.inside = [3, 1, 2] := by decide

def atomicSwap : Swap signature := Swap.ofAtoms X Y

example : ((atomicSwap : Permutation signature).perm :
    DisCoLean.Python.FinSet.Function).inside = [1, 0] := rfl

#check_failure Swap.ofAtoms (X.tensor Y) Z
#check_failure Swap.ofAtoms X Ty.unit
#check_failure Permutation.ofList (Ty.ofList (S := signature) [1, 2]) [1, 1]
#check_failure Permutation.ofList (Ty.ofList (S := signature) [1, 2]) [0, 2]
#check_failure Permutation.ofList (Ty.ofList (S := signature) [1, 2]) [0]
#check_failure DisCoLean.Symmetric.Layer.Component.permutation (Permutation.id X)
#check_failure DisCoLean.Symmetric.Layer.ofComponents (S := signature) [.wires X]

example : DisCoLean.Symmetric.Layer.Component.wires X =
    DisCoLean.Monoidal.Layer.Component.plumbing (Permutation.id X) := rfl

-- Identity permutations are empty diagrams, not identity-only layers.
example : (DisCoLean.Symmetric.Diagram.permutation
    (Permutation.ofList (Ty.ofList (S := signature) [1, 2, 3]) [0, 1, 2])).inside.length = 0 :=
  by decide

-- A swap of equal wire types is still not the identity permutation.
example : (DisCoLean.Symmetric.Diagram.permutation
    (Permutation.ofList (Ty.ofList (S := signature) [1, 1]) [1, 0])).inside.length = 1 :=
  by decide

end LayerSignatures
