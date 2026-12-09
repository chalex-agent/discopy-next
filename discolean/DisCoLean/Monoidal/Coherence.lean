import DisCoLean.ABC
import DisCoLean.Monoidal.Staircase.Functor
import DisCoLean.Monoidal.Functor
import DisCoLean.Monoidal.Normalisation

/-!
# The coherence of `discopy.monoidal`

`DisCoLean.ABC.monoidal` is the theory of `monoidal.Diagram` on the nose: the
laws of `abc.MonoidalCategory` but bifunctoriality, which the Python declares
broken for `==`. `toABC` makes a strict premonoidal category, e.g. the
staircases of `Staircase.Diagram`, a model of it, with the tensor of two
morphisms the first one first.

Up to interchange, `Monoidal.Diagram` on wires has every law, bifunctoriality
included (`Diagram.model_laws`). Its staircases are `Staircase.Diagram`, the
encoding of a diagram on wires: `toStaircase` and `ofStaircase` are inverse,
up to splitting a diagram into staircases (`ofStaircase_toStaircase`,
`toStaircase_ofStaircase`), so every diagram is interchangeable with the
decoding of its encoding. The coherence theorem `Diagram.free` is stated of
`Monoidal.Diagram` with its chosen relation: the functor that evaluates a
diagram, given where the generating objects and the boxes go, is the only
one up to the relation of the model.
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

end DisCoLean.Monoidal.Staircase.Diagram

/-! ## Staircases are the encoding of diagrams on wires -/

namespace DisCoLean.Monoidal.Diagram

  variable {S : Signature} [DecidableEq S.Ob]

  /-- The boxes_and_offsets of a staircase, as the boxes of a diagram on wires. -/
  def ofBoxItems (I : List (S.Box × Nat)) : List (Item (Plumbing.ty S)) :=
    I.map fun i => (.box i.1, i.2)

  theorem boxItems_ofBoxItems : ∀ I : List (S.Box × Nat), boxItems (ofBoxItems I) = I
    | [] => rfl
    | (b, o) :: I => by
      show boxItems ((Layer.Component.box b, o) :: ofBoxItems I) = _
      simp only [boxItems, boxItems_ofBoxItems I]

  theorem ofBoxItems_boxItems : ∀ {I : List (Item (Plumbing.ty S))},
      (∀ i ∈ I, ∃ b, i.1 = .box b) → ofBoxItems (boxItems I) = I
    | [], _ => rfl
    | (c, o) :: I, h => by
      obtain ⟨b, hb⟩ := h (c, o) List.mem_cons_self
      simp only at hb
      subst hb
      simp only [boxItems]
      show (Layer.Component.box b, o) :: ofBoxItems (boxItems I) = _
      rw [ofBoxItems_boxItems fun i hi => h i (List.mem_cons_of_mem _ hi)]

  theorem fits_ofBoxItems : ∀ {W : List S.Ob} {I : List (S.Box × Nat)}, Staircase.Fits W I →
      Fits W (ofBoxItems I)
    | _, [], _ => trivial
    | W, (b, o) :: I, ⟨hle, hd, hr⟩ => by
      have hlen : (W.take o).length = o := by simp; omega
      show Fits W ((Layer.Component.box b, o) :: ofBoxItems I)
      refine ⟨by simpa [Layer.Component.dom, Ty.length] using hle, ?_, fits_ofBoxItems hr⟩
      simp only [Layer.Component.dom, Ty.length, Ty.ofList_inside]
      conv_lhs => rw [← hd]
      simp [Staircase.Layer.at, Staircase.Layer.dom, List.drop_append, hlen]

  theorem isBox_ofBoxItems {I : List (S.Box × Nat)} :
      ∀ i ∈ ofBoxItems I, ∃ b, i.1 = .box b := fun i hi => by
    obtain ⟨⟨b, o⟩, -, rfl⟩ := List.mem_map.1 hi
    exact ⟨b, rfl⟩

  /-- `Diagram.decode` of a staircase: one layer for each box, at its offset. -/
  def ofStaircase (s : Staircase.Diagram S) : Diagram (Plumbing.ty S) :=
    decode (Ty.ofList s.dom) (ofBoxItems s.boxes_and_offsets)
      (decode?_isSome_of_fits (fits_ofBoxItems s.fits) fun i hi => by
        obtain ⟨b, hb⟩ := isBox_ofBoxItems i hi
        rw [hb]; rfl)

  theorem decode?_ofStaircase (s : Staircase.Diagram S) :
      decode? (Ty.ofList s.dom) (ofBoxItems s.boxes_and_offsets) = some (ofStaircase s) :=
    (Option.some_get _).symm

  theorem itemList_ofStaircase (s : Staircase.Diagram S) :
      (ofStaircase s).itemList = ofBoxItems s.boxes_and_offsets :=
    flatMap_decode?_go (decode?_spec (decode?_ofStaircase s)).2.1 (fits_ofBoxItems s.fits)
      isBox_ofBoxItems

  /-- Decoding a staircase then encoding it gives it back. -/
  theorem toStaircase_ofStaircase (s : Staircase.Diagram S) : (ofStaircase s).toStaircase = s := by
    apply Staircase.Diagram.ext_items
    · show (ofStaircase s).dom.inside = s.dom
      rw [(decode?_spec (decode?_ofStaircase s)).1]; rfl
    · show boxItems (ofStaircase s).itemList = s.boxes_and_offsets
      rw [itemList_ofStaircase, boxItems_ofBoxItems]

  /-- Encoding a diagram on wires then decoding it splits it into staircases,
  as `Diagram.to_staircases` does. -/
  theorem ofStaircase_toStaircase (f : Diagram (Plumbing.ty S)) :
      ofStaircase f.toStaircase = f.staircase := by
    obtain ⟨hdom, -, hst, -⟩ := decode?_spec (decode?_ofStaircase f.toStaircase)
    refine eq_of_itemList hst (staircase_isStaircase f) ?_ ?_
    · rw [hdom, ← (boundary_of_equiv (equiv_staircase f)).1]
      exact Ty.ofList_self f.dom
    · rw [itemList_ofStaircase, itemList_staircase]
      exact ofBoxItems_boxItems fun _ hi => isBox_of_mem_itemList hi

  /-- Every diagram on wires is interchangeable with the decoding of its
  encoding. -/
  theorem equiv_ofStaircase (f : Diagram (Plumbing.ty S)) : f ≈ ofStaircase f.toStaircase := by
    rw [ofStaircase_toStaircase]; exact equiv_staircase f

  /-! ## Coherence -/

  open CategoryTheory.ArrowBoundary (Hom)

  variable {Ob Ar : Type}

  /-- **Coherence of `discopy.monoidal`**: diagrams on wires, up to
  interchange, are the free model of `abc.MonoidalCategory`. Where the
  generating objects and the boxes go determines a functor to any model of
  its laws, the evaluation `Functor.toModel`, and every functor that sends them
  there agrees with it up to the relation of the model. Not proved: the
  uniqueness goes through `equiv_ofStaircase` and the decomposition of a
  staircase into whiskered boxes (`Staircase.Diagram.cons_eq`). -/
  theorem free (D : ABC.MonoidalCategory.Model Ob Ar) (laws : D.Laws)
      (F : @Monoidal.Functor S Ob Ar D.toMonoidalCategory) :
      letI := D.toSetoid
      ∃ G : (model (P := Plumbing.ty S)).Functor D,
        (∀ x, G.ob (Ty.ofList [x]) = F.ob x) ∧
        (∀ b, (G.map ⟨box b, rfl, rfl⟩ : Ar) ≈ (F.ar b : Ar)) ∧
        ∀ H : (model (P := Plumbing.ty S)).Functor D,
          (∀ x, H.ob (Ty.ofList [x]) = F.ob x) →
          (∀ b, (H.map ⟨box b, rfl, rfl⟩ : Ar) ≈ (F.ar b : Ar)) →
          ∀ {A B : Ty S} (f : Hom (model (P := Plumbing.ty S)).toArrowBoundary A B),
            (H.map f : Ar) ≈ (G.map f : Ar) :=
    ⟨Monoidal.Functor.toModel D laws F, fun x => D.tensorOb_unit (F.ob x),
      fun b => Monoidal.Functor.map_box_equiv (D := D) F laws b,
      fun H hob hbox {_ _} f => by
        obtain ⟨f, rfl, rfl⟩ := f
        exact Monoidal.Functor.mapRaw_unique (D := D) H F laws hob hbox f⟩

end DisCoLean.Monoidal.Diagram
