import DisCoLean.Monoidal
import DisCoLean.Monoidal.Coherence
import DisCoLean.Mathlib

/-!
# DisCoPy diagrams are the morphisms of the free premonoidal category

The model is `discopy.monoidal.Diagram` with one box per layer and no colours,
as `Diagram.encode` writes it. Morphisms are untyped, with `dom` and `cod` as
the Python has, so every law is a plain equality; a law about `f ≫ g` assumes
`cod f = dom g`. The definitions are restated by `rfl` and each theorem names
one broken implementation it rules out. `Audit.lean` covers this file, and
`test_monoidal.py` links the model to the Python, not a proof.
-/

namespace DisCoLean.Statements.Monoidal

open _root_.DisCoLean.Monoidal.Staircase
open _root_.DisCoLean.Monoidal (StrictPremonoidal Signature)

/-! ## Definitions: strict premonoidal categories -/

section
variable (C : StrictPremonoidal) (X Y Z : C.Ob) (f g h : C.Hom)

local infixl:65 " ≫ " => C.comp
local infixl:70 " ⊗ " => C.tensor
local infixr:75 " ⋊ " => C.whiskerLeft
local infixl:75 " ⋉ " => C.whiskerRight

/-- A category: identities and an associative composition. -/
theorem category_def (fg : C.cod f = C.dom g) (gh : C.cod g = C.dom h) :
    C.dom (C.id X) = X ∧ C.cod (C.id X) = X
    ∧ C.dom (f ≫ g) = C.dom f ∧ C.cod (f ≫ g) = C.cod g
    ∧ C.id (C.dom f) ≫ f = f ∧ f ≫ C.id (C.cod f) = f
    ∧ (f ≫ g) ≫ h = f ≫ (g ≫ h) :=
  ⟨C.dom_id X, C.cod_id X, C.dom_comp f g fg, C.cod_comp f g fg,
    C.id_comp f, C.comp_id f, C.assoc f g h fg gh⟩

/-- The objects are a monoid. -/
theorem monoid_def :
    C.unit ⊗ X = X ∧ X ⊗ C.unit = X ∧ (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) :=
  ⟨C.unit_tensor X, C.tensor_unit X, C.tensor_assoc X Y Z⟩

/-- Each object whiskers morphisms on the left and on the right, as a functor. -/
theorem whisker_def (fg : C.cod f = C.dom g) :
    C.dom (X ⋊ f) = X ⊗ C.dom f ∧ C.cod (X ⋊ f) = X ⊗ C.cod f
    ∧ C.dom (f ⋉ X) = C.dom f ⊗ X ∧ C.cod (f ⋉ X) = C.cod f ⊗ X
    ∧ X ⋊ C.id Y = C.id (X ⊗ Y) ∧ C.id X ⋉ Y = C.id (X ⊗ Y)
    ∧ X ⋊ (f ≫ g) = (X ⋊ f) ≫ (X ⋊ g) ∧ (f ≫ g) ⋉ X = (f ⋉ X) ≫ (g ⋉ X) :=
  ⟨C.dom_whiskerLeft X f, C.cod_whiskerLeft X f, C.dom_whiskerRight f X,
    C.cod_whiskerRight f X, C.whiskerLeft_id X Y, C.id_whiskerRight X Y,
    C.whiskerLeft_comp X f g fg, C.comp_whiskerRight f g X fg⟩

/-- Whiskering is strictly unital and associative. No interchange is asked. -/
theorem strict_def :
    C.unit ⋊ f = f ∧ f ⋉ C.unit = f
    ∧ (X ⊗ Y) ⋊ f = X ⋊ (Y ⋊ f) ∧ f ⋉ (X ⊗ Y) = (f ⋉ X) ⋉ Y
    ∧ (X ⋊ f) ⋉ Y = X ⋊ (f ⋉ Y) :=
  ⟨C.unit_whiskerLeft f, C.whiskerRight_unit f, C.tensor_whiskerLeft X Y f,
    C.whiskerRight_tensor f X Y, C.whisker_assoc X f Y⟩

/-- The tensor of two morphisms does the first one first. -/
theorem tensorHom_def : C.tensorHom f g = (f ⋉ C.dom g) ≫ (C.cod f ⋊ g) := rfl

/-- A strict premonoidal functor preserves all of it, on the nose. -/
theorem functor_def (D : StrictPremonoidal) (F : Functor C D) (fg : C.cod f = C.dom g) :
    D.dom (F.map f) = F.ob (C.dom f) ∧ D.cod (F.map f) = F.ob (C.cod f)
    ∧ F.map (C.id X) = D.id (F.ob X) ∧ F.map (f ≫ g) = D.comp (F.map f) (F.map g)
    ∧ F.ob C.unit = D.unit ∧ F.ob (X ⊗ Y) = D.tensor (F.ob X) (F.ob Y)
    ∧ F.map (X ⋊ f) = D.whiskerLeft (F.ob X) (F.map f)
    ∧ F.map (f ⋉ X) = D.whiskerRight (F.map f) (F.ob X) :=
  ⟨F.dom_map f, F.cod_map f, F.map_id X, F.map_comp f g fg, F.ob_unit,
    F.ob_tensor X Y, F.map_whiskerLeft X f, F.map_whiskerRight f X⟩

/-- The product of a list of objects. -/
theorem prod_def (Xs : List C.Ob) : C.prod [] = C.unit
    ∧ C.prod (X :: Xs) = X ⊗ C.prod Xs := ⟨rfl, rfl⟩

end

/-! ## Definitions: Diagram(S), for a signature `S` of objects and boxes -/

variable {S : Signature}

/-- A layer is a box between wires. -/
theorem layer_def (l : Layer S) : l.dom = l.left ++ S.dom l.box ++ l.right
    ∧ l.cod = l.left ++ S.cod l.box ++ l.right := ⟨rfl, rfl⟩

/-- A diagram is a domain and its boxes_and_offsets, as `Diagram.encode` writes them:
each box at its offset, decoded to a list of layers, each starting where the
previous one ends.
Rules out: boxes_and_offsets that do not fit, which Python's `Diagram.decode` rejects. -/
theorem diagram_def (X : List S.Ob) (l : Layer S) (ls : List (Layer S))
    (b : S.Box) (o : Nat) (I : List (S.Box × Nat)) :
    (Composable X [] ↔ True) ∧ codFrom X [] = X
    ∧ (Composable X (l :: ls) ↔ l.dom = X ∧ Composable l.cod ls)
    ∧ codFrom X (l :: ls) = codFrom l.cod ls
    ∧ Layer.at X b o = ⟨X.take o, b, X.drop (o + (S.dom b).length)⟩
    ∧ decode X ((b, o) :: I) = Layer.at X b o :: decode (Layer.at X b o).cod I
    ∧ (Fits X ((b, o) :: I) ↔ o + (S.dom b).length ≤ X.length
      ∧ (Layer.at X b o).dom = X ∧ Fits (Layer.at X b o).cod I)
    ∧ ∀ f : Diagram S, f.inside = decode f.dom f.boxes_and_offsets
      ∧ Composable f.dom f.inside ∧ f.cod = codFrom f.dom f.inside :=
  ⟨Iff.rfl, rfl, Iff.rfl, rfl, rfl, rfl, Iff.rfl, fun f => ⟨rfl, f.composable, rfl⟩⟩

variable [DecidableEq S.Ob]

/-- The identity is empty, composition concatenates, whiskering adds wires
to every layer, a box is one layer. -/
theorem operations_def (X : List S.Ob) (f g : Diagram S) (b : S.Box) :
    (Diagram.id X).dom = X ∧ (Diagram.id X).inside = []
    ∧ (f.cod = g.dom → (f.comp g).dom = f.dom
      ∧ (f.comp g).inside = f.inside ++ g.inside)
    ∧ (Diagram.whiskerLeft X f).dom = X ++ f.dom ∧ (Diagram.whiskerLeft X f).inside
      = f.inside.map (fun l => ⟨X ++ l.left, l.box, l.right⟩)
    ∧ (f.whiskerRight X).dom = f.dom ++ X ∧ (f.whiskerRight X).inside
      = f.inside.map (fun l => ⟨l.left, l.box, l.right ++ X⟩)
    ∧ (Diagram.box b).dom = S.dom b ∧ (Diagram.box b).inside = [⟨[], b, []⟩] :=
  ⟨rfl, rfl, fun h => ⟨Diagram.dom_comp h, Diagram.inside_comp h⟩,
    rfl, Diagram.inside_whiskerLeft X f, rfl, Diagram.inside_whiskerRight f X, rfl,
    Diagram.inside_box b⟩

/-! ## Theorems -/

/-- Diagram(S) is a strict premonoidal category, with these operations.
Rules out: whiskering that drops the wires of a layer, so that `Z ⋊ f` and
`f` end on different objects. -/
theorem premonoidal : let C := Diagram.premonoidal S
    C.Ob = List S.Ob ∧ C.Hom = Diagram S ∧ C.unit = ([] : List S.Ob)
    ∧ C.tensor = (List.append : List S.Ob → _) ∧ C.dom = (Diagram.dom : Diagram S → _)
    ∧ C.cod = (Diagram.cod : Diagram S → _) ∧ C.id = (Diagram.id : _ → Diagram S)
    ∧ C.comp = (Diagram.comp : Diagram S → _)
    ∧ C.whiskerLeft = (Diagram.whiskerLeft : _ → Diagram S → _)
    ∧ C.whiskerRight = (Diagram.whiskerRight : Diagram S → _) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The tensor of diagrams is `f ⋉ dom g` then `cod f ⋊ g`, as `Diagram.tensor`.
Rules out: a tensor that does the second diagram first. -/
theorem tensor_def (f g : Diagram S) : f.tensor g
    = (f.whiskerRight g.dom).comp (Diagram.whiskerLeft f.cod g) := rfl

/-- Interchange fails for boxes: the two orders of `f ⊗ g` are equal only
when `f` and `g` are one and the same scalar.
Rules out: a model that quotients diagrams by interchange. -/
theorem not_monoidal (f g : S.Box) :
    let (f', g') := (Diagram.box f, Diagram.box g)
    (f'.whiskerRight (S.dom g)).comp (Diagram.whiskerLeft (S.cod f) g')
      = (Diagram.whiskerLeft (S.dom f) g').comp (f'.whiskerRight (S.cod g))
    ↔ f = g ∧ S.dom f = [] ∧ S.cod f = [] := Diagram.interchange_iff f g

/-- Diagram(S) is free: objects of `C` for the generating objects, and for
each box a morphism between the products of its domain and codomain, extend
to a strict premonoidal functor.
Rules out: a functor that whiskers the image of a box on the wrong side. -/
theorem lift (C : StrictPremonoidal) (ob : S.Ob → C.Ob) (ar : S.Box → C.Hom)
    (dom : ∀ b, C.dom (ar b) = C.prod ((S.dom b).map ob))
    (cod : ∀ b, C.cod (ar b) = C.prod ((S.cod b).map ob)) :
    ∃ F : Functor (Diagram.premonoidal S) C,
      (∀ x, F.ob [x] = ob x) ∧ ∀ b, F.map (Diagram.box b) = ar b :=
  ⟨Lift.functor C ob ar dom cod, Lift.obs_singleton C ob, Lift.map_box C ob ar cod⟩

/-- The extension is unique: strict premonoidal functors from Diagram(S)
that agree on the generating objects and on the boxes are equal.
Rules out: a diagram that is not a composite of whiskered boxes. -/
theorem lift_unique (C : StrictPremonoidal) (F G : Functor (Diagram.premonoidal S) C)
    (ob : ∀ x, F.ob [x] = G.ob [x])
    (ar : ∀ b, F.map (Diagram.box b) = G.map (Diagram.box b)) : F = G :=
  Functor.unique F G ob ar

end DisCoLean.Statements.Monoidal

/-! ## The terms of `discopy.monoidal`

The model of `discopy.monoidal.TermBase` is its planar linear kappa calculus on
boxes of one output, for terms with no stack: `Open S Γ b` is `Γ ⊢ e : b`,
nameless, a variable being where it stands in `Γ`. -/

namespace DisCoLean.Statements.Monoidal.Term
open _root_.DisCoLean.Monoidal.Term _root_.DisCoLean.Monoidal.Staircase
open _root_.DisCoLean.Monoidal (StrictPremonoidal Signature)

variable {S : _root_.DisCoLean.Monoidal.Term.Signature} [DecidableEq S.Ob]

/-! ## Definitions: planar linear terms -/

/-- A variable is an identity, a call evaluates its arguments, the last one
first, then its box, and `let x = e in body` evaluates `e` where `x` stands,
between the wires of `Γ₁` and `Γ₂`, then the body. -/
theorem eval_def (x : S.Ob) (f : S.Box) (args : Args S Γ (S.dom f))
    (e : Open S Δ a) (body : Open S (Γ₁ ++ [a] ++ Γ₂) b)
    (e' : Open S Γ a) (rest : Args S Γ' Δ) :
    (Open.var x).eval = Diagram.id [x]
    ∧ (Open.call f args).eval = args.eval.comp (Diagram.box (S := S.diagrams) f)
    ∧ (Open.letIn (Γ₁ := Γ₁) (Γ₂ := Γ₂) e body).eval
      = (Diagram.whiskerLeft Γ₁ (e.eval.whiskerRight Γ₂)).comp body.eval
    ∧ (Args.nil : Args S [] []).eval = Diagram.id []
    ∧ (Args.cons e' rest).eval
      = (Diagram.whiskerLeft Γ rest.eval).comp (e'.eval.whiskerRight Δ) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Theorems -/

/-- A term `Γ ⊢ e : b` evaluates to a diagram from `Γ` to `b`.
Rules out: a `let` that puts the context of its expression right of the
context of its body. -/
theorem boundary (e : Open S Γ b) : e.eval.dom = Γ ∧ e.eval.cod = [b] := e.boundary

/-- `eta`, for a constant: a box applied to a variable for each of its inputs
evaluates to the box.
Rules out: arguments evaluated with their contexts in the reverse order. -/
theorem eta (f : S.Box) :
    (Open.call f (vars (S := S) (S.dom f))).eval = Diagram.box (S := S.diagrams) f :=
  eval_call_vars f

/-- `reading`: a diagram with one output reads as a term that evaluates back
to it, box for box.
Rules out: a reading that binds the outputs of a box at the wrong offset. -/
theorem reading (d : Diagram S.diagrams) (h : d.cod = [b]) : (toTerm d h).eval = d :=
  eval_toTerm d h

end DisCoLean.Statements.Monoidal.Term

/-!
# What is proved of the categories compiled from `discopy.abc`

`ABC.lean` is generated by `python -m discopy.lean` from the classes of
`discopy.abc`, and `test/lean.py` checks it is up to date. The theorems here
are about it: a compiled category is a category of Mathlib, and Diagram(S)
is the free model of the laws of `monoidal.Diagram`. `Audit.lean` covers this file.
-/

namespace DisCoLean.Statements.Monoidal.Coherence

/-- Equality: the laws here hold on the nose, so `≈` is `=`. -/
local instance (priority := low) onTheNose {α : Sort _} : Setoid α :=
  ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
open _root_.DisCoLean.Monoidal.Staircase DisCoLean
open _root_.DisCoLean.Monoidal (StrictPremonoidal Signature)

/-- A compiled category with its laws is a category of Mathlib whose
morphisms from `A` to `B` are those with this boundary.
Rules out: a compiled `cut` whose typing law does not let `comp` land in
the hom-set it should. -/
theorem toMathlib_hom {Ob : Type u} {Ar : Type v} (C : ABC.Category Ob Ar)
    (laws : C.Laws) (A B : C.Obj) :
    @Quiver.Hom _ (C.toMathlib laws).toQuiver A B
      = CategoryTheory.ArrowBoundary.Hom C.toArrowBoundary A.ob B.ob := rfl

/-- A strict premonoidal category has the laws of `ABC.monoidal`, those of
`abc.MonoidalCategory` but the bifunctoriality `monoidal.Diagram` declares
broken, the tensor of morphisms being `f ⋉ dom g` then `cod f ⋊ g`.
Rules out: a tensor of morphisms that is not the identity on identities. -/
theorem monoidal (C : StrictPremonoidal) :
    (∀ {A B D E} (f : CategoryTheory.ArrowBoundary.Hom C.toABC.toArrowBoundary A B)
      (g : CategoryTheory.ArrowBoundary.Hom C.toABC.toArrowBoundary D E),
      (C.toABC.tensor f g : C.Hom) = C.tensorHom f.val g.val) ∧ ABC.monoidal C.toABC :=
  ⟨fun _ _ => rfl, C.toABC_monoidal⟩

/-- Staircases have the laws of `ABC.monoidal` on the nose, not
bifunctoriality, which holds of diagrams up to interchange (`laws`).
Rules out: a compiled theory that keeps the bifunctoriality the Python
declares broken, which `DisCoLean.Statements.Monoidal.not_monoidal` refutes. -/
theorem diagram (S : Signature) [DecidableEq S.Ob] :
    ABC.monoidal (Diagram.premonoidal S).toABC := Diagram.monoidal S

/-- Staircases are the encoding of diagrams on wires: decoding a staircase
then encoding it gives it back, and encoding a diagram then decoding it gives
its staircases, to which it is interchangeable.
Rules out: an encoding that loses the offset of a box, or its order. -/
theorem encoding {S : Signature} [DecidableEq S.Ob] (s : Diagram S)
    (f : _root_.DisCoLean.Monoidal.Diagram (_root_.DisCoLean.Monoidal.Plumbing.ty S)) :
    (_root_.DisCoLean.Monoidal.Diagram.ofStaircase s).toStaircase = s
    ∧ _root_.DisCoLean.Monoidal.Diagram.ofStaircase f.toStaircase = f.staircase
    ∧ f ≈ _root_.DisCoLean.Monoidal.Diagram.ofStaircase f.toStaircase :=
  ⟨_root_.DisCoLean.Monoidal.Diagram.toStaircase_ofStaircase s, _root_.DisCoLean.Monoidal.Diagram.ofStaircase_toStaircase f,
    _root_.DisCoLean.Monoidal.Diagram.equiv_ofStaircase f⟩

/-- Diagrams on wires, up to interchange, have every law of
`abc.MonoidalCategory`, bifunctoriality included.
Rules out: an interchanger that changes the boundary or drops a box. -/
theorem laws {S : Signature} [DecidableEq S.Ob] :
    (_root_.DisCoLean.Monoidal.Diagram.model (P := _root_.DisCoLean.Monoidal.Plumbing.ty S)).Laws :=
  _root_.DisCoLean.Monoidal.Diagram.model_laws

/-- **Coherence of `discopy.monoidal`**: diagrams on wires, up to
interchange, are the free model of `abc.MonoidalCategory`. The evaluation of
the generating objects and boxes is a functor to any model, and the only one
up to the relation of the model.
Rules out: a relation too coarse to be free, e.g. one that identifies two
boxes, or too fine, e.g. equality on the nose, which `not_monoidal` refutes. -/
theorem free {S : Signature} [DecidableEq S.Ob] {Ob Ar : Type}
    (D : ABC.MonoidalCategory.Model Ob Ar) (laws : D.Laws)
    (F : @_root_.DisCoLean.Monoidal.Functor S Ob Ar D.toMonoidalCategory) :
    letI := D.toSetoid
    ∃ G : (_root_.DisCoLean.Monoidal.Diagram.model (P := _root_.DisCoLean.Monoidal.Plumbing.ty S)).Functor D,
      (∀ x, G.ob (_root_.DisCoLean.Monoidal.Ty.ofList [x]) = F.ob x) ∧
      (∀ b, (G.map ⟨_root_.DisCoLean.Monoidal.Diagram.box b, rfl, rfl⟩ : Ar) ≈ (F.ar b : Ar)) ∧
      ∀ H : (_root_.DisCoLean.Monoidal.Diagram.model (P := _root_.DisCoLean.Monoidal.Plumbing.ty S)).Functor D,
        (∀ x, H.ob (_root_.DisCoLean.Monoidal.Ty.ofList [x]) = F.ob x) →
        (∀ b, (H.map ⟨_root_.DisCoLean.Monoidal.Diagram.box b, rfl, rfl⟩ : Ar) ≈ (F.ar b : Ar)) →
        ∀ {A B : _root_.DisCoLean.Monoidal.Ty S} (f : CategoryTheory.ArrowBoundary.Hom
          (_root_.DisCoLean.Monoidal.Diagram.model (P := _root_.DisCoLean.Monoidal.Plumbing.ty S)).toArrowBoundary A B),
          (H.map f : Ar) ≈ (G.map f : Ar) :=
  _root_.DisCoLean.Monoidal.Diagram.free D laws F

end DisCoLean.Statements.Monoidal.Coherence
