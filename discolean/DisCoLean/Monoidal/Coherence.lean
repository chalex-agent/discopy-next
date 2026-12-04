import DisCoLean.ABC
import DisCoLean.Monoidal.Staircase.Functor

/-!
# The coherence of `discopy.monoidal`

`DisCoLean.ABC.monoidal` is the theory of `monoidal.Diagram`: the laws of
`abc.MonoidalCategory` but bifunctoriality, which the Python declares broken.
`toABC` makes the legacy strict premonoidal category a model, with the tensor
of two morphisms the first one first. The compiled interface now consumes
and returns boundary-checked `Hom`s, rather than total operations on raw
arrows; there is no conversion back to the legacy total-composition API.

The typed coherence statement `Diagram.free` is currently a proof stub:
Diagram(S) is the free model,
i.e. a functor of `abc.MonoidalCategory` from Diagram(S) to a model is given
by where it sends the generating objects and the boxes, and by nothing else.
-/

universe u v

/-- Equality: the laws here hold on the nose, so `≈` is `=`. -/
local instance (priority := low) onTheNose {α : Sort _} : Setoid α :=
  ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩

namespace DisCoLean.Monoidal.StrictPremonoidal

variable (C : StrictPremonoidal)

theorem tensorHom_eq (f g : C.Hom) : C.tensorHom f g
    = C.comp (C.whiskerRight f (C.dom g)) (C.whiskerLeft (C.cod f) g) := rfl

theorem composable_tensorHom (f g : C.Hom) :
    C.cod (C.whiskerRight f (C.dom g)) = C.dom (C.whiskerLeft (C.cod f) g) := by
  rw [C.cod_whiskerRight, C.dom_whiskerLeft]

theorem dom_tensorHom (f g : C.Hom) :
    C.dom (C.tensorHom f g) = C.tensor (C.dom f) (C.dom g) := by
  rw [tensorHom, C.dom_comp _ _ (C.composable_tensorHom f g), C.dom_whiskerRight]

theorem cod_tensorHom (f g : C.Hom) :
    C.cod (C.tensorHom f g) = C.tensor (C.cod f) (C.cod g) := by
  rw [tensorHom, C.cod_comp _ _ (C.composable_tensorHom f g), C.cod_whiskerLeft]

theorem id_tensorHom (X : C.Ob) (f : C.Hom) :
    C.tensorHom (C.id X) f = C.whiskerLeft X f := by
  have h := C.id_comp (C.whiskerLeft X f)
  rw [C.dom_whiskerLeft] at h
  rw [tensorHom, C.id_whiskerRight, C.cod_id, h]

theorem tensorHom_id (f : C.Hom) (X : C.Ob) :
    C.tensorHom f (C.id X) = C.whiskerRight f X := by
  have h := C.comp_id (C.whiskerRight f X)
  rw [C.cod_whiskerRight] at h
  rw [tensorHom, C.whiskerLeft_id, C.dom_id, h]

theorem tensorHom_assoc (f g h : C.Hom) :
    C.tensorHom (C.tensorHom f g) h = C.tensorHom f (C.tensorHom g h) := by
  have first : C.cod (C.whiskerRight f (C.tensor (C.dom g) (C.dom h)))
      = C.dom (C.whiskerLeft (C.cod f) (C.whiskerRight g (C.dom h))) := by
    rw [C.cod_whiskerRight, C.dom_whiskerLeft, C.dom_whiskerRight]
  have second : C.cod (C.whiskerLeft (C.cod f) (C.whiskerRight g (C.dom h)))
      = C.dom (C.whiskerLeft (C.cod f) (C.whiskerLeft (C.cod g) h)) := by
    rw [C.cod_whiskerLeft, C.dom_whiskerLeft, C.cod_whiskerRight, C.dom_whiskerLeft]
  rw [C.tensorHom_eq (C.tensorHom f g) h, cod_tensorHom, C.tensorHom_eq f g,
    C.comp_whiskerRight _ _ _ (C.composable_tensorHom f g), ← C.whiskerRight_tensor,
    C.whisker_assoc, C.tensor_whiskerLeft, C.tensorHom_eq f (C.tensorHom g h), dom_tensorHom,
    C.tensorHom_eq g h, C.whiskerLeft_comp _ _ _ (C.composable_tensorHom g h),
    C.assoc _ _ _ first second]

/-- A strict premonoidal category as an `abc.MonoidalCategory`, the tensor
of morphisms `f ⋉ dom g` then `cod f ⋊ g`. -/
def toABC : DisCoLean.ABC.MonoidalCategory C.Ob C.Hom where
  dom := C.dom
  cod := C.cod
  id X := ⟨C.id X, C.dom_id X, C.cod_id X⟩
  comp f g := ⟨C.comp f.val g.val,
    (C.dom_comp _ _ (f.property.2.trans g.property.1.symm)).trans f.property.1,
    (C.cod_comp _ _ (f.property.2.trans g.property.1.symm)).trans g.property.2⟩
  tensor f g := ⟨C.tensorHom f.val g.val,
    (C.dom_tensorHom _ _).trans (congrArg₂ C.tensor f.property.1 g.property.1),
    (C.cod_tensorHom _ _).trans (congrArg₂ C.tensor f.property.2 g.property.2)⟩
  tensorOb := C.tensor
  unitOb := C.unit
  tensorOb_assoc := C.tensor_assoc
  unitOb_tensor := C.unit_tensor
  tensorOb_unit := C.tensor_unit

/-- A strict premonoidal category has the laws of `monoidal.Diagram`. -/
theorem toABC_monoidal : DisCoLean.ABC.monoidal C.toABC := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B f
    change C.comp (C.id A) f.val = f.val ∧ f.val = C.comp f.val (C.id B)
    have dom : C.dom f.val = A := f.property.1
    have cod : C.cod f.val = B := f.property.2
    exact ⟨by simpa only [dom] using C.id_comp f.val,
      by simpa only [cod] using (C.comp_id f.val).symm⟩
  · exact fun _ _ _ _ f g h =>
      C.assoc f.val g.val h.val (f.property.2.trans g.property.1.symm)
        (g.property.2.trans h.property.1.symm)
  · exact fun X Y => (C.id_tensorHom X (C.id Y)).trans (C.whiskerLeft_id X Y)
  · exact fun _ _ _ _ _ _ f g h => C.tensorHom_assoc f.val g.val h.val
  · exact fun _ _ f => ⟨(C.id_tensorHom _ f.val).trans (C.unit_whiskerLeft f.val),
      ((C.tensorHom_id f.val _).trans (C.whiskerRight_unit f.val)).symm⟩
  · intro X _ _ _ f g
    show C.tensorHom (C.id X) (C.comp f.val g.val)
      = C.comp (C.tensorHom (C.id X) f.val) (C.tensorHom (C.id X) g.val)
    rw [C.id_tensorHom, C.id_tensorHom, C.id_tensorHom,
      C.whiskerLeft_comp _ _ _ (f.property.2.trans g.property.1.symm)]
  · intro X _ _ _ f g
    show C.tensorHom (C.comp f.val g.val) (C.id X)
      = C.comp (C.tensorHom f.val (C.id X)) (C.tensorHom g.val (C.id X))
    rw [C.tensorHom_id, C.tensorHom_id, C.tensorHom_id,
      C.comp_whiskerRight _ _ _ (f.property.2.trans g.property.1.symm)]
  · intro A B D E f g
    show C.tensorHom f.val g.val = C.comp (C.tensorHom f.val (C.id D))
      (C.tensorHom (C.id B) g.val)
    have cod : C.cod f.val = B := f.property.2
    have dom : C.dom g.val = D := g.property.1
    simpa only [C.tensorHom_id, C.id_tensorHom, dom, cod] using C.tensorHom_eq f.val g.val

end DisCoLean.Monoidal.StrictPremonoidal

namespace DisCoLean.Monoidal.Staircase.Diagram

open DisCoLean.ABC
open CategoryTheory.ArrowBoundary (Hom)

variable (S : Signature) [DecidableEq S.Ob]

/-- Diagram(S) has the laws of `monoidal.Diagram`. -/
theorem monoidal : DisCoLean.ABC.monoidal (premonoidal S).toABC :=
  (premonoidal S).toABC_monoidal

variable {S} {Ob : Type u} {Ar : Type v} (M : MonoidalCategory Ob Ar)

/-- Object interpretation for the typed interface, independent of the old
total-composition backend. -/
def mapOb (ob : S.Ob → Ob) (X : List S.Ob) : Ob :=
  X.foldr (fun x Y => M.tensorOb (ob x) Y) M.unitOb

/-- **Coherence of `discopy.monoidal`**: Diagram(S) is the free model of the
theory of `monoidal.Diagram`. A functor of `abc.MonoidalCategory` to a model
that sends each generating object and each box where given exists, and it
is unique. -/
theorem free (laws : DisCoLean.ABC.monoidal M) (ob : S.Ob → Ob)
    (ar : (b : S.Box) → Hom M.toArrowBoundary
      (mapOb M ob (S.dom b)) (mapOb M ob (S.cod b))) :
    ∃ F : MonoidalCategory.Functor (premonoidal S).toABC M,
      (∀ x, F.ob [x] = ob x) ∧ (∀ b, (F.map ⟨box b, rfl, rfl⟩ : Ar) = (ar b : Ar)) ∧
      ∀ G : MonoidalCategory.Functor (premonoidal S).toABC M,
        (∀ x, G.ob [x] = ob x) →
        (∀ b, (G.map ⟨box b, rfl, rfl⟩ : Ar) = (ar b : Ar)) → G = F := sorry

end DisCoLean.Monoidal.Staircase.Diagram
