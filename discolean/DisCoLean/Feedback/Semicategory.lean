import DisCoLean.Feedback.Category

/-!
# Monoidal semicategories

A semicategory is a category without identities. The laws of a strict
premonoidal category mention an identity only as an argument of the tensor,
`X ⊗ f` being `id X ⊗ f`, so they are stated without one once the whiskering
by an object is primitive: a strict premonoidal semicategory is a
semicategory whose objects are a monoid that whiskers the morphisms on either
side, and a strict monoidal one asks the interchange law, on whiskerings.
Every strict premonoidal category is one, and every strict feedback category
a monoidal one.

Identities come back cheaply. In a strict monoidal semicategory a morphism
`e` from the unit to itself whiskers to a morphism `e ⊗ X` on every object,
which commutes with every morphism, `whiskerRight_central`, and is idempotent
when `e` is, `whiskerRight_idempotent`: an identity of the unit gives every
object a central idempotent.
-/

namespace DisCoLean.Feedback

universe u v

open DisCoLean.Monoidal

/-- A semicategory, with `comp f g` meaning `f` then `g`: a category without
identities. Morphisms are untyped, see `DisCoLean.Cat.Category`. -/
structure Semicategory where
  Ob : Type u
  Hom : Type v
  dom : Hom → Ob
  cod : Hom → Ob
  comp : Hom → Hom → Hom
  dom_comp : ∀ f g, cod f = dom g → dom (comp f g) = dom f
  cod_comp : ∀ f g, cod f = dom g → cod (comp f g) = cod g
  assoc : ∀ f g h, cod f = dom g → cod g = dom h →
    comp (comp f g) h = comp f (comp g h)

/-- A strict premonoidal semicategory: the objects are a monoid, each object
whiskers morphisms on either side, preserving composition, and the
whiskerings are strictly unital, associative and commute with each other.
These are the laws of `StrictPremonoidal` that mention no identity. -/
structure StrictPremonoidalSemicategory extends Semicategory.{u, v} where
  unit : Ob
  tensor : Ob → Ob → Ob
  unit_tensor : ∀ X, tensor unit X = X
  tensor_unit : ∀ X, tensor X unit = X
  tensor_assoc : ∀ X Y Z, tensor (tensor X Y) Z = tensor X (tensor Y Z)
  whiskerLeft : Ob → Hom → Hom
  whiskerRight : Hom → Ob → Hom
  dom_whiskerLeft : ∀ X f, dom (whiskerLeft X f) = tensor X (dom f)
  cod_whiskerLeft : ∀ X f, cod (whiskerLeft X f) = tensor X (cod f)
  dom_whiskerRight : ∀ f X, dom (whiskerRight f X) = tensor (dom f) X
  cod_whiskerRight : ∀ f X, cod (whiskerRight f X) = tensor (cod f) X
  whiskerLeft_comp : ∀ X f g, cod f = dom g →
    whiskerLeft X (comp f g) = comp (whiskerLeft X f) (whiskerLeft X g)
  comp_whiskerRight : ∀ f g X, cod f = dom g →
    whiskerRight (comp f g) X = comp (whiskerRight f X) (whiskerRight g X)
  unit_whiskerLeft : ∀ f, whiskerLeft unit f = f
  whiskerRight_unit : ∀ f, whiskerRight f unit = f
  tensor_whiskerLeft : ∀ X Y f,
    whiskerLeft (tensor X Y) f = whiskerLeft X (whiskerLeft Y f)
  whiskerRight_tensor : ∀ f X Y,
    whiskerRight f (tensor X Y) = whiskerRight (whiskerRight f X) Y
  whisker_assoc : ∀ X f Y,
    whiskerRight (whiskerLeft X f) Y = whiskerLeft X (whiskerRight f Y)

/-- A strict monoidal semicategory: a strict premonoidal one whose
whiskerings commute, the interchange law. -/
structure StrictMonoidalSemicategory extends StrictPremonoidalSemicategory.{u, v} where
  exchange : ∀ f g, comp (whiskerRight f (dom g)) (whiskerLeft (cod f) g)
    = comp (whiskerLeft (dom f) g) (whiskerRight f (cod g))

/-- A strict premonoidal category is a strict premonoidal semicategory. -/
def _root_.DisCoLean.Monoidal.StrictPremonoidal.semicategory (C : StrictPremonoidal.{u, v}) :
    StrictPremonoidalSemicategory.{u, v} :=
  { C with }

/-- A strict feedback category, a strict monoidal category, is a strict
monoidal semicategory. -/
def StrictFeedback.semicategory (C : StrictFeedback.{u, v}) :
    StrictMonoidalSemicategory.{u, v} :=
  { C.toStrictPremonoidal.semicategory with exchange := C.exchange }

namespace StrictMonoidalSemicategory

variable (S : StrictMonoidalSemicategory.{u, v})

/-- A morphism from the unit to itself, whiskered by an object, commutes with
every morphism. -/
theorem whiskerRight_central (e t : S.Hom) (dom_e : S.dom e = S.unit)
    (cod_e : S.cod e = S.unit) : S.comp (S.whiskerRight e (S.dom t)) t
      = S.comp t (S.whiskerRight e (S.cod t)) := by
  have key := S.exchange e t
  rwa [dom_e, cod_e, S.unit_whiskerLeft] at key

/-- An idempotent of the unit whiskers to an idempotent of every object. -/
theorem whiskerRight_idempotent (e : S.Hom) (X : S.Ob) (dom_e : S.dom e = S.unit)
    (cod_e : S.cod e = S.unit) (idempotent : S.comp e e = e) :
    S.comp (S.whiskerRight e X) (S.whiskerRight e X) = S.whiskerRight e X := by
  rw [← S.comp_whiskerRight e e X (cod_e.trans dom_e.symm), idempotent]

end StrictMonoidalSemicategory

end DisCoLean.Feedback
