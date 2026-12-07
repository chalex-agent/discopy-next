import DisCoLean.Monoidal.Model

namespace DisCoLean.Monoidal

variable {S : Signature} {P : Plumbing S}

/-- Interpret the generators in a free or semantic monoidal category. -/
structure Functor (S : Signature) (Ob Ar : Type) [C : ABC.MonoidalCategory Ob Ar] where
  ob : S.Ob → Ob
  ar : let eval := fun xs : List S.Ob => xs.foldr (fun x Y => C.tensorOb (ob x) Y) C.unitOb
    (b : S.Box) → CategoryTheory.ArrowBoundary.Hom C
      (eval (S.dom b)) (eval (S.cod b))

namespace Functor

section Evaluation

variable {Ob Ar : Type} [C : ABC.MonoidalCategory Ob Ar]

def mapTy (F : Functor S Ob Ar) (X : Ty S) : Ob :=
  X.inside.foldr (fun x Y => C.tensorOb (F.ob x) Y) C.unitOb

def mapLayer (F : Functor S Ob Ar)
    (plumbing : (p : P.Ar) → CategoryTheory.ArrowBoundary.Hom C
      (F.mapTy (P.dom p)) (F.mapTy (P.cod p))) (l : Layer P) :
    CategoryTheory.ArrowBoundary.Hom C (F.mapTy l.dom) (F.mapTy l.cod) :=
  go l.inside
where
  go (xs : List (Layer.Component P)) :
      CategoryTheory.ArrowBoundary.Hom C
        (F.mapTy (xs.foldr (Ty.tensor ·.dom ·) Ty.unit))
        (F.mapTy (xs.foldr (Ty.tensor ·.cod ·) Ty.unit)) :=
    match xs with
    | [] => C.id C.unitOb
    | c :: cs =>
      let head : CategoryTheory.ArrowBoundary.Hom C (F.mapTy c.dom) (F.mapTy c.cod) :=
        match c with
        | .plumbing p => plumbing p
        | .box b => F.ar b
      let image := C.tensor head (go cs)
      ⟨image.val, sorry⟩

/-- Every level reuses the path fold. Only plumbing interpretation changes. -/
def mapWith (F : Functor S Ob Ar)
    (plumbing : (p : P.Ar) → CategoryTheory.ArrowBoundary.Hom C
      (F.mapTy (P.dom p)) (F.mapTy (P.cod p))) (f : Diagram P) :
    CategoryTheory.ArrowBoundary.Hom C (F.mapTy f.dom) (F.mapTy f.cod) :=
  Cat.Functor.map (C := C.toCategory) ⟨F.mapTy, F.mapLayer plumbing⟩ f

def map [DecidableEq S.Ob] (F : Functor S Ob Ar) (f : Diagram (Plumbing.ty S)) :
    CategoryTheory.ArrowBoundary.Hom C (F.mapTy f.dom) (F.mapTy f.cod) :=
  F.mapWith (fun X => C.id (F.mapTy X)) f

theorem map_respects [DecidableEq S.Ob] [Setoid Ar] [C.Laws]
    (F : Functor S Ob Ar) {f g : Diagram (Plumbing.ty S)} (h : f ≈ g) :
    (F.map f : Ar) ≈ (F.map g : Ar) := sorry

end Evaluation

variable {Ob Ar : Type}

/-- Package the evaluator with every generated preservation obligation,
using the target model's chosen relation, including for semantic targets. -/
def toModel [DecidableEq S.Ob] (D : ABC.MonoidalCategory.Model Ob Ar)
    (_laws : D.Laws) (F : @Functor S Ob Ar D.toMonoidalCategory) :
    (Diagram.model (P := Plumbing.ty S)).Functor D where
  ob := F.mapTy
  map f := (F.map f.val).cast (congrArg F.mapTy f.property.1)
    (congrArg F.mapTy f.property.2)
  respects := sorry
  map_id := sorry
  map_comp := sorry
  map_tensor := sorry
  ob_tensorOb := sorry
  ob_unitOb := sorry

end Functor
end DisCoLean.Monoidal
