import DisCoLean.ABC.Model

/-!
# The laws of a monoidal model on raw arrows

The operations of `abc.MonoidalCategory` take and return homs, but the value
they return depends only on the raw arrows they are given: the boundaries of
a hom are those of its arrow. `compAr`, `tensorAr` and `idAr` are the
operations on raw arrows, composition defaulting to its first argument where
the Python raises, and the laws of a model are restated on them, each with
the boundary hypotheses it needs. Proofs about evaluation then fold raw
arrows and track their boundaries separately, as the Python does.
-/

namespace DisCoLean.ABC.MonoidalCategory.Model

  open CategoryTheory.ArrowBoundary (Hom)

  variable {Ob Ar : Type} [D : MonoidalCategory.Model Ob Ar]

  /-- The identity, as a raw arrow. -/
  def idAr (X : Ob) : Ar := (D.id X).val

  /-- Composition of raw arrows: `f` alone where they do not compose. -/
  noncomputable def compAr (f g : Ar) : Ar :=
    open Classical in
    if h : D.cod f = D.dom g then (D.comp ⟨f, rfl, rfl⟩ ⟨g, h.symm, rfl⟩).val else f

  /-- The tensor of raw arrows. -/
  def tensorAr (f g : Ar) : Ar := (D.tensor ⟨f, rfl, rfl⟩ ⟨g, rfl, rfl⟩).val

  @[simp] theorem dom_idAr (X : Ob) : D.dom (idAr X) = X := (D.id X).property.1
  @[simp] theorem cod_idAr (X : Ob) : D.cod (idAr X) = X := (D.id X).property.2

  theorem comp_val {A B C : Ob} (f : Hom D.toArrowBoundary A B) (g : Hom D.toArrowBoundary B C) :
      (D.comp f g).val = compAr f.val g.val := by
    obtain ⟨f, rfl, rfl⟩ := f
    obtain ⟨g, hg, rfl⟩ := g
    simp only [compAr, hg.symm, ↓reduceDIte]

  theorem tensor_val {A B C E : Ob} (f : Hom D.toArrowBoundary A B)
      (g : Hom D.toArrowBoundary C E) : (D.tensor f g).val = tensorAr f.val g.val := by
    obtain ⟨f, rfl, rfl⟩ := f
    obtain ⟨g, rfl, rfl⟩ := g
    rfl

  theorem dom_compAr {f g : Ar} (h : D.cod f = D.dom g) : D.dom (compAr f g) = D.dom f := by
    simp only [compAr, h, ↓reduceDIte]; exact (D.comp _ _).property.1

  theorem cod_compAr {f g : Ar} (h : D.cod f = D.dom g) : D.cod (compAr f g) = D.cod g := by
    simp only [compAr, h, ↓reduceDIte]; exact (D.comp _ _).property.2

  @[simp] theorem dom_tensorAr (f g : Ar) :
      D.dom (tensorAr f g) = D.tensorOb (D.dom f) (D.dom g) := (D.tensor _ _).property.1

  @[simp] theorem cod_tensorAr (f g : Ar) :
      D.cod (tensorAr f g) = D.tensorOb (D.cod f) (D.cod g) := (D.tensor _ _).property.2

  theorem dom_eq_of_equiv {f g : Ar} (h : f ≈ g) : D.dom f = D.dom g :=
    congrArg Prod.fst (D.equiv_boundary h)

  theorem cod_eq_of_equiv {f g : Ar} (h : f ≈ g) : D.cod f = D.cod g :=
    congrArg Prod.snd (D.equiv_boundary h)

  variable (laws : D.Laws)
  include laws

  theorem id_compAr (f : Ar) : compAr (idAr (D.dom f)) f ≈ f := by
    have := (laws.unitality _ _ ⟨f, rfl, rfl⟩).1
    simp only [Hom.cast_val, comp_val] at this; exact this

  theorem compAr_id (f : Ar) : compAr f (idAr (D.cod f)) ≈ f := by
    have := (laws.unitality _ _ ⟨f, rfl, rfl⟩).2
    simp only [Hom.cast_val, comp_val] at this
    exact Setoid.symm this

  theorem compAr_assoc {f g h : Ar} (fg : D.cod f = D.dom g) (gh : D.cod g = D.dom h) :
      compAr (compAr f g) h ≈ compAr f (compAr g h) := by
    have := laws.associativity _ _ _ _ ⟨f, rfl, fg⟩ ⟨g, rfl, gh⟩ ⟨h, rfl, rfl⟩
    simp only [Hom.cast_val, comp_val] at this; exact this

  theorem compAr_congr {f f' g g' : Ar} (hf : f ≈ f') (hg : g ≈ g') (h : D.cod f = D.dom g) :
      compAr f g ≈ compAr f' g' := by
    have h1 := D.equiv_boundary hf
    have h2 := D.equiv_boundary hg
    simp only [Prod.mk.injEq] at h1 h2
    have := laws.comp_congruence (D.dom f) (D.cod f) (D.cod g) ⟨f, rfl, rfl⟩
      ⟨f', h1.1.symm, h1.2.symm⟩ ⟨g, h.symm, rfl⟩ ⟨g', h2.1.symm.trans h.symm, h2.2.symm⟩ hf hg
    simp only [Hom.cast_val, comp_val] at this; exact this

  theorem tensorAr_congr {f f' g g' : Ar} (hf : f ≈ f') (hg : g ≈ g') :
      tensorAr f g ≈ tensorAr f' g' := by
    have h1 := D.equiv_boundary hf
    have h2 := D.equiv_boundary hg
    simp only [Prod.mk.injEq] at h1 h2
    have := laws.tensor_congruence (D.dom f) (D.cod f) (D.dom g) (D.cod g) ⟨f, rfl, rfl⟩
      ⟨f', h1.1.symm, h1.2.symm⟩ ⟨g, rfl, rfl⟩ ⟨g', h2.1.symm, h2.2.symm⟩ hf hg
    simp only [tensor_val] at this; exact this

  theorem tensorAr_idAr (X Y : Ob) :
      tensorAr (idAr X) (idAr Y) ≈ (idAr (D.tensorOb X Y) : Ar) := by
    have := laws.tensor_unitality X Y
    simp only [Hom.cast_val, tensor_val] at this; exact this

  theorem tensorAr_assoc (f g h : Ar) :
      tensorAr (tensorAr f g) h ≈ tensorAr f (tensorAr g h) := by
    have := laws.tensor_associativity _ _ _ _ _ _ ⟨f, rfl, rfl⟩ ⟨g, rfl, rfl⟩ ⟨h, rfl, rfl⟩
    simp only [Hom.cast_val, tensor_val] at this; exact this

  theorem unit_tensorAr (f : Ar) : tensorAr (idAr D.unitOb) f ≈ f := by
    have := (laws.tensor_unit _ _ ⟨f, rfl, rfl⟩).1
    simp only [Hom.cast_val, tensor_val] at this; exact this

  theorem tensorAr_unit (f : Ar) : tensorAr f (idAr D.unitOb) ≈ f := by
    have := (laws.tensor_unit _ _ ⟨f, rfl, rfl⟩).2
    simp only [Hom.cast_val, tensor_val] at this
    exact Setoid.symm this

  /-- Bifunctoriality, the interchange law. -/
  theorem compAr_tensorAr {f g h k : Ar} (fh : D.cod f = D.dom h) (gk : D.cod g = D.dom k) :
      compAr (tensorAr f g) (tensorAr h k) ≈ tensorAr (compAr f h) (compAr g k) := by
    have := laws.bifunctoriality _ _ _ _ _ _ ⟨f, rfl, fh⟩ ⟨g, rfl, gk⟩ ⟨h, rfl, rfl⟩ ⟨k, rfl, rfl⟩
    simp only [Hom.cast_val, comp_val, tensor_val] at this; exact this

  /-- `f ⊗ g` is `f` beside identities, then `g` beside identities. -/
  theorem tensorAr_eq_comp (f g : Ar) :
      tensorAr f g ≈ compAr (tensorAr f (idAr (D.dom g))) (tensorAr (idAr (D.cod f)) g) := by
    refine Setoid.symm (Setoid.trans (compAr_tensorAr laws (by simp) (by simp)) ?_)
    exact tensorAr_congr laws (compAr_id laws f) (id_compAr laws g)

  /-- The same, the second one first. -/
  theorem tensorAr_eq_comp' (f g : Ar) :
      tensorAr f g ≈ compAr (tensorAr (idAr (D.dom f)) g) (tensorAr f (idAr (D.cod g))) := by
    refine Setoid.symm (Setoid.trans (compAr_tensorAr laws (by simp) (by simp)) ?_)
    exact tensorAr_congr laws (id_compAr laws f) (compAr_id laws g)

  /-- Whiskering on the left is a functor. -/
  theorem tensorAr_idAr_compAr (X : Ob) {f g : Ar} (fg : D.cod f = D.dom g) :
      tensorAr (idAr X) (compAr f g) ≈ compAr (tensorAr (idAr X) f) (tensorAr (idAr X) g) := by
    refine Setoid.symm (Setoid.trans (compAr_tensorAr laws (by simp) fg) ?_)
    exact tensorAr_congr laws (by simpa using id_compAr laws (idAr X)) (Setoid.refl _)

  /-- Whiskering on the right is a functor. -/
  theorem compAr_tensorAr_idAr (X : Ob) {f g : Ar} (fg : D.cod f = D.dom g) :
      tensorAr (compAr f g) (idAr X) ≈ compAr (tensorAr f (idAr X)) (tensorAr g (idAr X)) := by
    refine Setoid.symm (Setoid.trans (compAr_tensorAr laws fg (by simp)) ?_)
    exact tensorAr_congr laws (Setoid.refl _) (by simpa using id_compAr laws (idAr X))

  /-- Composition on the right respects the relation. -/
  theorem compAr_congr_right (f : Ar) {g g' : Ar} (hg : g ≈ g') (h : D.cod f = D.dom g) :
      compAr f g ≈ compAr f g' := compAr_congr laws (Setoid.refl f) hg h

  /-- Composition on the left respects the relation. -/
  theorem compAr_congr_left {f f' : Ar} (g : Ar) (hf : f ≈ f') (h : D.cod f = D.dom g) :
      compAr f g ≈ compAr f' g := compAr_congr laws hf (Setoid.refl g) h

end DisCoLean.ABC.MonoidalCategory.Model
