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

namespace Hierarchy

open DisCoLean
open Monoidal (Ty)
open LayerSignatures (signature X Y Z)

-- Canonical plumbing retains braid data, not just its wire permutation.
def over : Braided.Braid signature := Braided.Braid.ofAtoms X Y
def under : Braided.Braid signature := Braided.Braid.ofAtoms X Y true
def fullTwist : Braided.BraidWord signature := Braided.BraidWord.ofNormal (X.tensor Y) 2 []

example : over.val.cod.inside = [2, 1] := by decide
example : under.val.cod.inside = [2, 1] := by decide
example : over.val ≠ under.val := by decide
example : fullTwist.cod.inside = [1, 2] := by decide
example : fullTwist.isIdentity = false := rfl
example : (Symmetric.Permutation.ofBraidWord fullTwist).cod.inside = [1, 2] := by decide
example : (Symmetric.Diagram.permutation
    (Symmetric.Permutation.ofBraidWord fullTwist)).inside.length = 0 := by decide

-- Python's [1, -2]: negative half-twist power and two asymmetric factors.
def mixed : Braided.BraidWord signature :=
  let dom := X.tensor (Y.tensor Z)
  Braided.BraidWord.ofNormal dom (-1) [
    (Symmetric.Permutation.ofList dom [0, 2, 1]).perm,
    (Symmetric.Permutation.ofList dom [2, 0, 1]).perm]

example : mixed.cod.inside = [2, 3, 1] := by decide

example : _root_.Braid.descents [1, 2, 0] = [1] := by decide
example : _root_.Braid.descents [1, 2, 0] true = [0] := by decide
example : _root_.Braid.isLeftNormalForm 3 (-1) [[1, 2, 0]] = true := by decide
example : _root_.Braid.isLeftNormalForm 3 0 [[1, 0, 2], [1, 0, 2]] = true := by decide
example : _root_.Braid.isLeftNormalForm 3 0 [[1, 0, 2], [0, 2, 1]] = false := by decide

#check_failure Braided.Braid.ofAtoms (X.tensor Y) Z
#check_failure Braided.BraidWord.ofNormal X 1 []
#check_failure Braided.BraidWord.ofWord (X.tensor Y) [0]
#check_failure Braided.BraidWord.ofWord (X.tensor Y) [2]
#check_failure Braided.BraidWord.ofWord (X.tensor Y) [-2]

def crossingLayer : Braided.Layer signature := Braided.Layer.ofComponents [
  Braided.Layer.Component.braid over, .box 1]

example : crossingLayer.dom.inside = [1, 2, 1] := by decide
example : crossingLayer.cod.inside = [2, 1, 2, 3] := by decide
example : (Braided.Diagram.braidWord (Braided.BraidWord.id X)).inside.length = 0 := by decide

def twist : Balanced.Twist signature := Balanced.Twist.ofAtom X

example : twist.dagger.is_dagger = true := rfl
example : twist ≠ twist.dagger := by decide
example : Symmetric.Braid signature := Symmetric.Swap.ofAtoms X Y
#check_failure Balanced.Twist.ofAtom (X.tensor Y)
#check_failure Balanced.Twist.ofAtom (Ty.unit (S := signature))

-- Extending the box alphabet does not transport or quotient object types.
example : Ty (Balanced.signature signature) = Ty signature := rfl
example : (Balanced.Diagram.twisting twist).val.dom.inside = [1] := rfl
example : (Balanced.Diagram.twisting twist).val.cod.inside = [1] := rfl
example : (Symmetric.Diagram.twist X).val.inside.length = 0 := rfl

section TypedPrograms

variable {S : Monoidal.Signature} [DecidableEq S.Ob] (A B : Ty S)
  (m : Monoidal.Diagram (Monoidal.Plumbing.ty S)) (b : Braided.Diagram S)
  (t : Balanced.Diagram S)

example : ABC.SpacialCategory (Ty S) (Spacial.Diagram S) := inferInstance
example : ABC.BraidedCategory (Ty S) (Braided.Diagram S) := inferInstance
example : ABC.BraidedCategory (Ty S) (Balanced.Diagram S) := inferInstance
example : ABC.BraidedCategory (Ty S) (Symmetric.Diagram S) := inferInstance

example : Hom Braided.Diagram.category m.dom m.cod := Braided.Diagram.cast m
example : Hom Balanced.Diagram.category b.dom b.cod := Balanced.Diagram.cast b
example : Hom Symmetric.Diagram.category t.dom t.cod := Symmetric.Diagram.fromBalanced t

example : Hom Braided.Diagram.category (A.tensor B) (A.tensor B) :=
  Braided.Diagram.category.comp (Braided.Diagram.braid A B)
    (Braided.Diagram.braid_inverse A B)

example : Hom Balanced.Diagram.category A A := Balanced.Diagram.twist A

end TypedPrograms

end Hierarchy

namespace ModelContracts

open DisCoLean

-- The inheritance diamond shares operations AND its chosen relation.
example {C0 C1 : Type} (C : DaggerMonoidalCategory.Model C0 C1) :
    C.toDaggerCategoryModel.toCategoryModel.toCategory =
      C.toMonoidalCategoryModel.toCategoryModel.toCategory := rfl

example {C0 C1 : Type} (C : DaggerMonoidalCategory.Model C0 C1) :
    C.toDaggerCategoryModel.toSetoid = C.toMonoidalCategoryModel.toSetoid := rfl

example {C0 C1 : Type} (C : SymmetricCategory.Model C0 C1) [h : C.Laws] :
    C.toBalancedCategoryModel.Laws := h.toBalancedCategory

-- A semantic model requires neither syntax nor a normal form.
@[instance_reducible] def parityScalars : MonoidalCategory.Model Unit Nat where
  toMonoidalCategory := Evaluation.scalars
  r m n := m % 2 = n % 2
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  equiv_boundary := fun _ => rfl

local instance : Setoid Nat := parityScalars.toSetoid

local instance : DecidableRel parityScalars.r :=
  fun m n => inferInstanceAs (Decidable (m % 2 = n % 2))

example : parityScalars.toCategoryModel.equiv? 2 4 = true := by decide
example : parityScalars.toCategoryModel.equiv? 1 4 = false := by decide

-- Preservation is intentionally up to parity, not equality of programs.
def shift : parityScalars.toCategoryModel.Functor parityScalars.toCategoryModel where
  ob := id
  map f := ⟨f.val + 2, rfl, rfl⟩
  respects := by
    intro A B f g h
    change f.val % 2 = g.val % 2 at h
    change (f.val + 2) % 2 = (g.val + 2) % 2
    omega
  map_id := by
    intro X
    change 2 % 2 = 0 % 2
    rfl
  map_comp := by
    intro A B C f g
    change (f.val + g.val + 2) % 2 = (f.val + 2 + (g.val + 2)) % 2
    omega

example : (shift.map (parityScalars.id ())).val = 2 := rfl
example : (shift.map (parityScalars.id ())).val ≠ (parityScalars.id ()).val := by decide
example : parityScalars.r (shift.map (parityScalars.id ())).val
    (parityScalars.id ()).val := shift.map_id ()

example : (parityScalars.toMonoidalCategory.toTwoCategory.objects.comp
    ⟨(), rfl, rfl⟩ ⟨(), rfl, rfl⟩).val = () := rfl

example {C0 C1 : Type} (C : Category.Model C0 C1) (N : C.Normalising)
    (f : C1) (h : N.normalisable f) : Hom C (C.dom f) (C.cod f) :=
  N.normalForm f (_h := h)

end ModelContracts

namespace ColouredRegions

  open DisCoLean
  open Monoidal.Colouring

  -- One scalar lives at region 2; the other generator spans 0 → 1 → 2.
  abbrev signature : Monoidal.Signature :=
    ⟨Bool, Bool, (fun b => if b then [false, true] else []),
      (fun b => if b then [false, true] else [])⟩

  abbrev colouring : Monoidal.Colouring signature where
    Region := Nat
    source b := if b then 1 else 0
    target b := if b then 2 else 1
    boxRegion b := if b then 0 else 2
    domTyped b := by cases b <;> decide
    codTyped b := by cases b <;> decide
    parallel b := rfl

  abbrev plumbing := Monoidal.Plumbing.ty signature

  def X : colouring.Ty := ⟨0, [false], by decide⟩
  def Y : colouring.Ty := ⟨1, [true], by decide⟩

  example : (colouring.objectCategory.comp ⟨X, rfl, rfl⟩ ⟨Y, rfl, rfl⟩).val.inside =
      [false, true] := rfl

  -- Reversed noncomposable wires are rejected, not silently concatenated.
  example : ¬ Cat.Composable colouring.wireGraph 0 [true, false] := by decide

  example : (Cat.Arrow.id (G := colouring.wireGraph) 0 : colouring.Ty) ≠
      Cat.Arrow.id (G := colouring.wireGraph) 1 := by decide

  example : componentsTyped (C := colouring) (P := plumbing) 0 [.box true] := by decide
  example : ¬ componentsTyped (C := colouring) (P := plumbing) 0 [.box false] := by decide
  example : componentsTyped (C := colouring) (P := plumbing) 2 [.box false] := by decide

  def scalar : Diagram colouring plumbing := Diagram.box false

  example : (Diagram.twoCategory (C := colouring) (P := plumbing)).objects =
      colouring.objectCategory.toUnindexedCategory := rfl

  example : scalar.dom.dom = 2 := rfl
  example : scalar.dom.inside = [] := rfl
  example : scalar.cod.dom = 2 := rfl

  -- Well-typed input is not enough: the permuted output must typecheck too.
  def reversed : Symmetric.Permutation signature :=
    Symmetric.Permutation.ofList (Monoidal.Ty.ofList [false, true]) [1, 0]

  example : ¬ componentTyped (C := colouring)
      (P := Symmetric.Plumbing.permutation signature) 0 (.plumbing reversed) := by decide

  -- Singleton-region enrichment preserves and computes on the original word.
  example : (Diagram.forget (lift
      (Monoidal.Diagram.box (P := plumbing) true))).val.inside.length = 1 := by decide

end ColouredRegions

/-! Interchange, orbit and normalisation compute, mirroring the doctests of
`monoidal.Diagram.interchange`, `normalize` and `InterchangeEquation`. -/
namespace Interchange

open DisCoLean.Monoidal

-- f g : X → X (0, 1), e : X → 1 (2), s : 1 → X (3), scalars s0 s1 (4, 5)
abbrev signature : Signature := ⟨Nat, Nat,
  (fun b => if b ≤ 2 then [0] else []),
  (fun b => if b ≤ 1 ∨ b = 3 then [0] else [])⟩

abbrev P := Plumbing.ty signature

def X : Ty signature := Ty.ofList [0]
def XX : Ty signature := Ty.ofList [0, 0]

def fg : Diagram P := Diagram.decode XX [(.box 0, 0), (.box 1, 1)]
def gf : Diagram P := Diagram.decode XX [(.box 1, 1), (.box 0, 0)]
def seq : Diagram P := Diagram.decode X [(.box 0, 0), (.box 1, 0)]
def qes : Diagram P := Diagram.decode X [(.box 1, 0), (.box 0, 0)]

#check_failure (Diagram.decode XX [(.box 0, 2)] : Diagram P)

example : Diagram.orbit fg = [fg, gf] := by decide
example : (Diagram.orbit seq).length = 1 := by decide
example : fg ≈ gf := by decide
example : ¬ seq ≈ qes := by decide

def es : Diagram P := Diagram.decode X [(.box 2, 0), (.box 3, 0)]
example : Diagram.steps es =
    [Diagram.decode X [(.box 3, 0), (.box 2, 1)], Diagram.decode X [(.box 3, 1), (.box 2, 0)]] :=
  by decide
example : Diagram.steps (Diagram.decode X [(.box 3, 0), (.box 2, 0)] : Diagram P) = [] := by decide

-- A scalar does not cross a wire.
example : ¬ (Diagram.decode X [(.box 4, 0)] : Diagram P) ≈ Diagram.decode X [(.box 4, 1)] :=
  by decide

def four : Diagram P :=
  DisCoLean.Cat.Arrow.box (Layer.ofComponents [.box 0, .box 1, .box 0, .box 1])
example : four.isStaircase = false := by decide
example : four.to_staircases.length = 4 := by decide
example : (Diagram.orbit four).length = 24 := by decide

example : Diagram.normalize false gf = [fg] := by decide
example : Diagram.normalize false fg = [] := by decide
example : Diagram.normalize true fg = [gf] := by decide
example : (Diagram.normal_form gf (_h := by decide)).val = fg := by decide

def s0s1 : Diagram P := Diagram.decode Ty.unit [(.box 4, 0), (.box 5, 0)]
def s1s0 : Diagram P := Diagram.decode Ty.unit [(.box 5, 0), (.box 4, 0)]
example : Diagram.normalize false s0s1 = [s1s0, s0s1] := by decide
example : ¬ Diagram.normalisable s0s1 := by decide

-- The normal form is complete on boundary-connected diagrams: two scalars are
-- not, nor is a scalar beside a wire, but one scalar alone is connected.
example : es.is_boundary_connected = true := by decide
example : s0s1.is_boundary_connected = false := by decide
example : (Diagram.decode X [(.box 4, 0)] : Diagram P).is_boundary_connected = false := by decide
example : (Diagram.decode Ty.unit [(.box 4, 0)] : Diagram P).is_boundary_connected = true := by decide

-- Python's biased tensor: `f @ g == f @ X >> X @ g`, and whiskering twice
-- merges the wires into one component, as `Layer.normalise` does.
example : Diagram.tensor (Diagram.box 0 : Diagram P) (Diagram.box 1) = fg := by decide
example : (Diagram.whiskerLeft X (Diagram.whiskerLeft X (Diagram.box 0 : Diagram P)).val).val =
    (Diagram.whiskerLeft XX (Diagram.box 0)).val := by decide
example : ((Diagram.whiskerLeft XX (Diagram.box 0 : Diagram P)).val.inside.map
    (·.inside.length)) = [2] := by decide
-- The tensor is associative on the nose: wires are strict plumbing.
def box0 : Diagram P := Diagram.box 0
def box1 : Diagram P := Diagram.box 1
def box2 : Diagram P := Diagram.box 2
example : (box0.tensor box2).tensor box1 = box0.tensor (box2.tensor box1) := by decide

example : seq.canInterchange ⟨0, by decide⟩ ⟨1, by decide⟩ = false := by decide
example : fg.interchange ⟨1, by decide⟩ ⟨0, by decide⟩ = gf := by decide

end Interchange
