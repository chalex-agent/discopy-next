/-
Copyright (c) 2026 nightmare6728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: nightmare6728
-/
module

public import DisCoLean.Mathlib.CategoryTheory.Category.Unindexed

/-!
# Unindexed two-dimensional category operations

Objects bound 1-cells; 1-cells bound 2-cells. Horizontal composition is
composition in the object category, rather than a total monoid operation.
All cell carriers remain unindexed; hom subtypes package local typing.
-/

@[expose] public section

namespace CategoryTheory

open ArrowBoundary (Hom)

/-- A globular pair of categories with a horizontal composition.
Laws are deliberately separate from the computational operations. -/
class UnindexedTwoCategory (Region : Type u) (Ob : Type v) (Ar : Type w) where
  objects : UnindexedCategory Region Ob
  arrows : UnindexedCategory Ob Ar
  parallel : ∀ f : Ar,
    objects.dom (arrows.dom f) = objects.dom (arrows.cod f) ∧
    objects.cod (arrows.dom f) = objects.cod (arrows.cod f)
  horizontal : {a b c : Region} →
    {X Y : Hom objects a b} → {U V : Hom objects b c} →
    Hom arrows X.val Y.val → Hom arrows U.val V.val →
    Hom arrows (objects.comp X U).val (objects.comp Y V).val

namespace UnindexedTwoCategory

/-- Laws for objects use actual equality; 2-cells may use a setoid. -/
class Laws (C : UnindexedTwoCategory Region Ob Ar) [Setoid Ar] : Prop where
  equiv_boundary : ∀ {f g : Ar}, f ≈ g →
    (C.arrows.dom f, C.arrows.cod f) = (C.arrows.dom g, C.arrows.cod g)
  objects_id_comp : ∀ (X : Ob),
    (C.objects.comp (C.objects.id (C.objects.dom X)) ⟨X, rfl, rfl⟩).val = X
  objects_comp_id : ∀ (X : Ob),
    (C.objects.comp ⟨X, rfl, rfl⟩ (C.objects.id (C.objects.cod X))).val = X
  objects_assoc : ∀ {a b c d} (X : Hom C.objects a b)
    (Y : Hom C.objects b c) (Z : Hom C.objects c d),
    (C.objects.comp (C.objects.comp X Y) Z).val =
      (C.objects.comp X (C.objects.comp Y Z)).val
  vertical_id_comp : ∀ (f : Ar),
    (C.arrows.comp (C.arrows.id (C.arrows.dom f)) ⟨f, rfl, rfl⟩).val ≈ f
  vertical_comp_id : ∀ (f : Ar),
    (C.arrows.comp ⟨f, rfl, rfl⟩ (C.arrows.id (C.arrows.cod f))).val ≈ f
  vertical_assoc : ∀ {A B D E} (f : Hom C.arrows A B)
    (g : Hom C.arrows B D) (h : Hom C.arrows D E),
    (C.arrows.comp (C.arrows.comp f g) h).val ≈
      (C.arrows.comp f (C.arrows.comp g h)).val
  horizontal_id : ∀ {a b c} (X : Hom C.objects a b) (Y : Hom C.objects b c),
    (C.horizontal (C.arrows.id X.val) (C.arrows.id Y.val)).val ≈
      (C.arrows.id (C.objects.comp X Y).val).val
  horizontal_left_unit : ∀ {a b} {X Y : Hom C.objects a b}
    (f : Hom C.arrows X.val Y.val),
    (C.horizontal (C.arrows.id (C.objects.id a).val) f).val ≈ f.val
  horizontal_right_unit : ∀ {a b} {X Y : Hom C.objects a b}
    (f : Hom C.arrows X.val Y.val),
    (C.horizontal f (C.arrows.id (C.objects.id b).val)).val ≈ f.val
  horizontal_assoc : ∀ {a b c d} {X Y : Hom C.objects a b}
    {U V : Hom C.objects b c} {R T : Hom C.objects c d}
    (f : Hom C.arrows X.val Y.val) (g : Hom C.arrows U.val V.val)
    (h : Hom C.arrows R.val T.val),
    (C.horizontal (C.horizontal f g) h).val ≈
      (C.horizontal f (C.horizontal g h)).val
  vertical_congruence : ∀ {X Y Z} (f f' : Hom C.arrows X Y)
    (g g' : Hom C.arrows Y Z), f.val ≈ f'.val → g.val ≈ g'.val →
    (C.arrows.comp f g).val ≈ (C.arrows.comp f' g').val
  horizontal_congruence : ∀ {a b c} {X Y : Hom C.objects a b}
    {U V : Hom C.objects b c}
    (f f' : Hom C.arrows X.val Y.val) (g g' : Hom C.arrows U.val V.val),
    f.val ≈ f'.val → g.val ≈ g'.val →
    (C.horizontal f g).val ≈ (C.horizontal f' g').val
  interchange : ∀ {a b c} {X Y Z : Hom C.objects a b}
    {U V W : Hom C.objects b c}
    (f : Hom C.arrows X.val Y.val) (g : Hom C.arrows Y.val Z.val)
    (h : Hom C.arrows U.val V.val) (k : Hom C.arrows V.val W.val),
    (C.horizontal (C.arrows.comp f g) (C.arrows.comp h k)).val ≈
      (C.arrows.comp (C.horizontal f h) (C.horizontal g k)).val

end UnindexedTwoCategory
end CategoryTheory
