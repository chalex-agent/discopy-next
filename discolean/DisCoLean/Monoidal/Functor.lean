import DisCoLean.Monoidal.Normalisation
import DisCoLean.ABC.Raw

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

  /-- The image of a word of generating objects. -/
  def obs (F : Functor S Ob Ar) (xs : List S.Ob) : Ob :=
    xs.foldr (fun x Y => C.tensorOb (F.ob x) Y) C.unitOb

  def mapTy (F : Functor S Ob Ar) (X : Ty S) : Ob := F.obs X.inside

  theorem obs_append (F : Functor S Ob Ar) (A B : List S.Ob) :
      F.obs (A ++ B) = C.tensorOb (F.obs A) (F.obs B) := by
    induction A with
    | nil => exact (C.unitOb_tensor _).symm
    | cons x A ih =>
      show C.tensorOb (F.ob x) (F.obs (A ++ B)) = C.tensorOb (C.tensorOb (F.ob x) (F.obs A)) (F.obs B)
      rw [ih, C.tensorOb_assoc]

  theorem mapTy_tensor (F : Functor S Ob Ar) (X Y : Ty S) :
      F.mapTy (X.tensor Y) = C.tensorOb (F.mapTy X) (F.mapTy Y) := F.obs_append _ _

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
        (C.tensor head (go cs)).cast (F.mapTy_tensor _ _).symm (F.mapTy_tensor _ _).symm

  /-- Every level reuses the path fold. Only plumbing interpretation changes. -/
  def mapWith (F : Functor S Ob Ar)
      (plumbing : (p : P.Ar) → CategoryTheory.ArrowBoundary.Hom C
        (F.mapTy (P.dom p)) (F.mapTy (P.cod p))) (f : Diagram P) :
      CategoryTheory.ArrowBoundary.Hom C (F.mapTy f.dom) (F.mapTy f.cod) :=
    Cat.Functor.map (C := C.toCategory) ⟨F.mapTy, F.mapLayer plumbing⟩ f

  def map [DecidableEq S.Ob] (F : Functor S Ob Ar) (f : Diagram (Plumbing.ty S)) :
      CategoryTheory.ArrowBoundary.Hom C (F.mapTy f.dom) (F.mapTy f.cod) :=
    F.mapWith (fun X => C.id (F.mapTy X)) f

  end Evaluation

  /-! ## Evaluation on raw arrows

  The image of a diagram on wires as a raw arrow of a model: the composite of
  its layers, each the tensor of its components, is equivalent to the
  composite of its boxes_and_offsets, each a box between identities (`map_equiv`). Items
  that a right interchanger swaps evaluate to equivalent arrows, by
  bifunctoriality in the model (`evalItems_moveItems`), which is what makes
  evaluation respect interchange. -/

  section Raw

  open ABC.MonoidalCategory.Model

  variable [DecidableEq S.Ob] {Ob Ar : Type} [D : ABC.MonoidalCategory.Model Ob Ar]
    (F : Functor S Ob Ar)

  omit [DecidableEq S.Ob] in
  @[simp] theorem mapTy_eq (X : Ty S) : F.mapTy X = F.obs X.inside := rfl
  omit [DecidableEq S.Ob] in
  @[simp] theorem obs_nil : F.obs [] = D.unitOb := rfl

  /-- The image of a component of a layer on wires. -/
  def componentAr : Layer.Component (Plumbing.ty S) → Ar
    | .plumbing X => idAr (F.mapTy X)
    | .box b => (F.ar b).val

  theorem dom_componentAr (c : Layer.Component (Plumbing.ty S)) :
      D.dom (F.componentAr c) = F.obs c.dom.inside := by
    cases c with
    | plumbing X => exact dom_idAr _
    | box b => exact (F.ar b).property.1

  theorem cod_componentAr (c : Layer.Component (Plumbing.ty S)) :
      D.cod (F.componentAr c) = F.obs c.cod.inside := by
    cases c with
    | plumbing X => exact cod_idAr _
    | box b => exact (F.ar b).property.2

  /-- The image of the components of a layer: their tensor. -/
  def layerAr (cs : List (Layer.Component (Plumbing.ty S))) : Ar :=
    cs.foldr (fun c a => tensorAr (F.componentAr c) a) (idAr D.unitOb)

  theorem dom_layerAr (cs : List (Layer.Component (Plumbing.ty S))) :
      D.dom (F.layerAr cs) = F.obs (Layer.domOf cs) := by
    induction cs with
    | nil => exact dom_idAr _
    | cons c cs ih =>
      show D.dom (tensorAr (F.componentAr c) (F.layerAr cs)) = _
      rw [dom_tensorAr, dom_componentAr, ih, Layer.domOf_cons, obs_append]

  theorem cod_layerAr (cs : List (Layer.Component (Plumbing.ty S))) :
      D.cod (F.layerAr cs) = F.obs (Layer.codOf cs) := by
    induction cs with
    | nil => exact cod_idAr _
    | cons c cs ih =>
      show D.cod (tensorAr (F.componentAr c) (F.layerAr cs)) = _
      rw [cod_tensorAr, cod_componentAr, ih, Layer.codOf_cons, obs_append]

  theorem mapLayer_go_val (cs : List (Layer.Component (Plumbing.ty S))) :
      (mapLayer.go F (fun X => D.id (F.mapTy X)) cs).val = F.layerAr cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      change (D.tensor _ (mapLayer.go F (fun X => D.id (F.mapTy X)) cs)).val = _
      rw [tensor_val, ih]
      cases c <;> rfl

  /-- The functor on paths of layers that `map` folds. -/
  def layerFunctor : @Cat.Functor (Layer.graph (Plumbing.ty S)) Ob Ar D.toCategory :=
    ⟨F.mapTy, F.mapLayer (fun X => D.id (F.mapTy X))⟩

  theorem map_go_val {A : Ob} : ∀ (X : Ty S) (ls : List (Layer (Plumbing.ty S)))
      (h : Cat.Composable (Layer.graph (Plumbing.ty S)) X ls)
      (acc : CategoryTheory.ArrowBoundary.Hom D.toArrowBoundary A (F.layerFunctor.ob X)),
      (Cat.Functor.map.go F.layerFunctor X ls h acc).val
        = ls.foldl (fun a l => compAr a (F.layerAr l.inside)) acc.val
    | _, [], _, _ => rfl
    | _, l :: ls, h, acc => by
      rw [Cat.Functor.map.go, map_go_val _ ls h.2, List.foldl_cons, comp_val,
        CategoryTheory.ArrowBoundary.Hom.cast_val]
      exact congrArg (fun x => ls.foldl _ (compAr acc.val x)) (mapLayer_go_val F l.inside)

  /-- The image of a diagram, as a raw arrow: the composite of its layers. -/
  theorem map_val (f : Diagram (Plumbing.ty S)) :
      (F.map f).val = f.inside.foldl (fun a l => compAr a (F.layerAr l.inside))
        (idAr (F.mapTy f.dom)) :=
    map_go_val F _ _ _ _

  /-- The image of an item on the wires `W`: its component between identities. -/
  def itemAr (W : List S.Ob) (i : Diagram.Item (Plumbing.ty S)) : Ar :=
    tensorAr (idAr (F.obs (W.take i.2)))
      (tensorAr (F.componentAr i.1) (idAr (F.obs (W.drop (i.2 + i.1.dom.length)))))

  /-- The composite of boxes_and_offsets from the wires `W`, after the arrow `a`. -/
  noncomputable def evalItems : List S.Ob → List (Diagram.Item (Plumbing.ty S)) → Ar → Ar
    | _, [], a => a
    | W, i :: I, a => evalItems (replaceAt W i.2 i.1.dom.length i.1.cod.inside) I
        (compAr a (F.itemAr W i))

  theorem dom_itemAr {W : List S.Ob} {i : Diagram.Item (Plumbing.ty S)}
      (hs : (W.drop i.2).take i.1.dom.length = i.1.dom.inside) :
      D.dom (F.itemAr W i) = F.obs W := by
    rw [itemAr, dom_tensorAr, dom_idAr, dom_tensorAr, dom_componentAr, dom_idAr, ← hs,
      ← obs_append, ← obs_append]
    congr 1
    have := replaceAt_take_drop W i.2 i.1.dom.length
    simp only [replaceAt, Ty.length] at this ⊢
    rw [← List.append_assoc]; exact this

  theorem cod_itemAr (W : List S.Ob) (i : Diagram.Item (Plumbing.ty S)) :
      D.cod (F.itemAr W i) = F.obs (replaceAt W i.2 i.1.dom.length i.1.cod.inside) := by
    rw [itemAr, cod_tensorAr, cod_idAr, cod_tensorAr, cod_componentAr, cod_idAr,
      ← obs_append, ← obs_append, replaceAt, List.append_assoc]

  theorem boundary_evalItems : ∀ {W : List S.Ob} {I : List (Diagram.Item (Plumbing.ty S))} {a : Ar},
      D.cod a = F.obs W → Diagram.Fits W I →
      D.dom (F.evalItems W I a) = D.dom a ∧ D.cod (F.evalItems W I a) = F.obs (foldItems W I)
    | _, [], _, ha, _ => ⟨rfl, ha⟩
    | W, i :: I, a, ha, ⟨_, hs, hI⟩ => by
      have hc : D.cod a = D.dom (F.itemAr W i) := ha.trans (F.dom_itemAr hs).symm
      obtain ⟨h1, h2⟩ := boundary_evalItems (W := replaceAt W i.2 i.1.dom.length i.1.cod.inside)
        (I := I) (a := compAr a (F.itemAr W i)) ((cod_compAr hc).trans (F.cod_itemAr W i)) hI
      exact ⟨h1.trans (dom_compAr hc), h2⟩

  theorem evalItems_append : ∀ (W : List S.Ob) (I J : List (Diagram.Item (Plumbing.ty S))) (a : Ar),
      F.evalItems W (I ++ J) a = F.evalItems (foldItems W I) J (F.evalItems W I a)
    | _, [], _, _ => rfl
    | W, i :: I, J, _ => evalItems_append (replaceAt W i.2 i.1.dom.length i.1.cod.inside) I J _

  variable (laws : D.Laws)
  include laws

  theorem evalItems_congr : ∀ {W : List S.Ob} {I : List (Diagram.Item (Plumbing.ty S))} {a a' : Ar},
      a ≈ a' → D.cod a = F.obs W → Diagram.Fits W I → F.evalItems W I a ≈ F.evalItems W I a'
    | _, [], _, _, h, _, _ => h
    | W, i :: I, a, a', h, ha, ⟨_, hs, hI⟩ => by
      have hc : D.cod a = D.dom (F.itemAr W i) := ha.trans (F.dom_itemAr hs).symm
      show F.evalItems _ I (compAr a (F.itemAr W i)) ≈ F.evalItems _ I (compAr a' (F.itemAr W i))
      exact evalItems_congr (compAr_congr_left laws _ h hc)
        ((cod_compAr hc).trans (F.cod_itemAr W i)) hI

  /-- The composite of boxes_and_offsets after `a` is `a` then their composite. -/
  theorem evalItems_acc : ∀ {W : List S.Ob} {I : List (Diagram.Item (Plumbing.ty S))} {a : Ar},
      D.cod a = F.obs W → Diagram.Fits W I →
      F.evalItems W I a ≈ compAr a (F.evalItems W I (idAr (F.obs W)))
    | _, [], a, ha, _ => by
      show a ≈ compAr a _
      rw [← ha]; exact Setoid.symm (compAr_id laws a)
    | W, i :: I, a, ha, ⟨_, hs, hI⟩ => by
      have hd := F.dom_itemAr hs
      have hc : D.cod a = D.dom (F.itemAr W i) := ha.trans hd.symm
      have hi : D.cod (F.itemAr W i) = F.obs (replaceAt W i.2 i.1.dom.length i.1.cod.inside) :=
        F.cod_itemAr W i
      have hid : D.cod (idAr (F.obs W)) = D.dom (F.itemAr W i) := by rw [cod_idAr, hd]
      show F.evalItems _ I (compAr a (F.itemAr W i))
        ≈ compAr a (F.evalItems _ I (compAr (idAr (F.obs W)) (F.itemAr W i)))
      have e1 := evalItems_acc (a := compAr a (F.itemAr W i)) ((cod_compAr hc).trans hi) hI
      have e2 := evalItems_acc (a := F.itemAr W i) hi hI
      have e3 : F.evalItems _ I (compAr (idAr (F.obs W)) (F.itemAr W i))
          ≈ F.evalItems _ I (F.itemAr W i) :=
        F.evalItems_congr laws (by rw [← hd]; exact id_compAr laws _)
          ((cod_compAr hid).trans hi) hI
      obtain ⟨hdE, -⟩ := F.boundary_evalItems (a := idAr (F.obs
        (replaceAt W i.2 i.1.dom.length i.1.cod.inside))) (I := I) (cod_idAr _) hI
      refine Setoid.trans e1 (Setoid.trans (compAr_assoc laws hc (hi.trans (hdE.trans
        (dom_idAr _)).symm)) (Setoid.symm ?_))
      refine compAr_congr_right laws a (Setoid.trans e3 e2) ?_
      rw [ha, (F.boundary_evalItems (cod_compAr hid |>.trans hi) hI).1, dom_compAr hid, dom_idAr]

  /-- Identities beside identities are the identity on the concatenation. -/
  theorem idAr_append (A B : List S.Ob) :
      tensorAr (idAr (F.obs A)) (idAr (F.obs B)) ≈ (idAr (F.obs (A ++ B)) : Ar) := by
    rw [obs_append]; exact tensorAr_idAr laws _ _

  /-- Whiskering by `A` then by `B` is whiskering by `A ++ B`. -/
  theorem tensorAr_idAr_assoc (A B : List S.Ob) (f : Ar) :
      tensorAr (idAr (F.obs A)) (tensorAr (idAr (F.obs B)) f)
        ≈ tensorAr (idAr (F.obs (A ++ B))) f :=
    Setoid.trans (Setoid.symm (tensorAr_assoc laws _ _ _))
      (tensorAr_congr laws (F.idAr_append laws A B) (Setoid.refl f))

  /-- A layer from `Pre ++ domOf cs` on wires: its components beside the wires
  `Pre`, after `a`, are the composite of its boxes_and_offsets. -/
  theorem layer_items : ∀ (cs : List (Layer.Component (Plumbing.ty S))) (Pre : List S.Ob) (a : Ar),
      D.cod a = F.obs (Pre ++ Layer.domOf cs) →
      compAr a (tensorAr (idAr (F.obs Pre)) (F.layerAr cs))
        ≈ F.evalItems (Pre ++ Layer.domOf cs) (Layer.itemsFrom Pre.length cs) a
    | [], Pre, a, ha => by
      simp only [Layer.domOf_nil, List.append_nil] at ha ⊢
      show compAr a (tensorAr (idAr (F.obs Pre)) (idAr D.unitOb)) ≈ a
      have e : tensorAr (idAr (F.obs Pre)) (idAr D.unitOb) ≈ (idAr (F.obs Pre) : Ar) := by
        have := tensorAr_idAr laws (F.obs Pre) D.unitOb
        rwa [D.tensorOb_unit] at this
      refine Setoid.trans (compAr_congr_right laws a e (by simp [ha])) ?_
      rw [← ha]; exact compAr_id laws a
    | .plumbing X :: cs, Pre, a, ha => by
      have hw : (Layer.Component.plumbing X : Layer.Component (Plumbing.ty S)).isWires = true :=
        Diagram.isWires_plumbing X
      have hX : (Layer.Component.plumbing X : Layer.Component (Plumbing.ty S)).dom = X := rfl
      rw [Diagram.itemsFrom_cons_wires hw, Layer.domOf_cons, hX]
      rw [Layer.domOf_cons, hX] at ha
      have ih := layer_items cs (Pre ++ X.inside) a (by rw [ha, List.append_assoc])
      rw [List.length_append, List.append_assoc] at ih
      refine Setoid.trans (compAr_congr_right laws a (F.tensorAr_idAr_assoc laws Pre X.inside _)
        (by rw [ha]; simp [dom_layerAr, obs_append, hX])) ih
    | .box b :: cs, Pre, a, ha => by
      have hw : (Layer.Component.box b : Layer.Component (Plumbing.ty S)).isWires = false := rfl
      rw [Diagram.itemsFrom_cons_item hw, Layer.domOf_cons]
      rw [Layer.domOf_cons] at ha
      set v := F.componentAr (.box b)
      set R := Layer.domOf cs
      have hv : D.dom v = F.obs (S.dom b) := F.dom_componentAr (.box b)
      have hv' : D.cod v = F.obs (S.cod b) := F.cod_componentAr (.box b)
      have hr : D.dom (F.layerAr cs) = F.obs R := F.dom_layerAr cs
      let It := tensorAr (idAr (F.obs Pre)) (tensorAr v (idAr (F.obs R)))
      let Y := tensorAr (idAr (F.obs Pre)) (tensorAr (idAr (F.obs (S.cod b))) (F.layerAr cs))
      have hIt : F.itemAr (Pre ++ ((Layer.Component.box (P := Plumbing.ty S) b).dom.inside ++ R))
          (.box b, Pre.length) = It := by
        have ht : (Pre ++ (S.dom b ++ R)).take Pre.length = Pre := List.take_left' rfl
        have hd : (Pre ++ (S.dom b ++ R)).drop (Pre.length + (S.dom b).length) = R := by
          rw [← List.append_assoc]; exact List.drop_left' (by simp)
        show tensorAr (idAr (F.obs ((Pre ++ (S.dom b ++ R)).take Pre.length)))
          (tensorAr v (idAr (F.obs ((Pre ++ (S.dom b ++ R)).drop
            (Pre.length + (S.dom b).length))))) = It
        rw [ht, hd]
      have e1 : tensorAr v (F.layerAr cs)
          ≈ compAr (tensorAr v (idAr (F.obs R))) (tensorAr (idAr (F.obs (S.cod b))) (F.layerAr cs)) := by
        have := tensorAr_eq_comp laws v (F.layerAr cs)
        rwa [hr, hv'] at this
      have hc1 : D.cod (tensorAr v (idAr (F.obs R)))
          = D.dom (tensorAr (idAr (F.obs (S.cod b))) (F.layerAr cs)) := by simp [hv', hr]
      have e2 := tensorAr_idAr_compAr laws (F.obs Pre) hc1
      have hcIt : D.cod It = D.dom Y := by simp [It, Y, hv', hr]
      have hdIt : D.dom It = F.obs (Pre ++ (S.dom b ++ R)) := by simp [It, hv, obs_append]
      have hdom : D.cod a = D.dom It := by
        rw [ha, hdIt]; rfl
      have ih := layer_items cs (Pre ++ S.cod b) (compAr a It)
        (by rw [cod_compAr hdom]; simp [It, R, hv', obs_append])
      rw [List.length_append, List.append_assoc] at ih
      show _ ≈ F.evalItems (replaceAt (Pre ++ ((Layer.Component.box (P := Plumbing.ty S) b).dom.inside ++ R)) Pre.length
        (Layer.Component.box (P := Plumbing.ty S) b).dom.length (Layer.Component.box (P := Plumbing.ty S) b).cod.inside) _
        (compAr a (F.itemAr _ (.box b, Pre.length)))
      rw [hIt]
      have hrep : replaceAt (Pre ++ ((Layer.Component.box (P := Plumbing.ty S) b).dom.inside ++ R)) Pre.length
          (Layer.Component.box (P := Plumbing.ty S) b).dom.length (Layer.Component.box (P := Plumbing.ty S) b).cod.inside
          = Pre ++ (S.cod b ++ R) := by
        simp [replaceAt, Layer.Component.dom, Layer.Component.cod, Ty.length, List.drop_append]
      rw [hrep]
      have hcod : (Layer.Component.box b : Layer.Component (Plumbing.ty S)).cod.length
          = (S.cod b).length := rfl
      rw [hcod]
      refine Setoid.trans (compAr_congr_right laws a
        (Setoid.trans (tensorAr_congr laws (Setoid.refl _) e1) e2)
        (by rw [ha]; simp [R, dom_layerAr, obs_append, Layer.Component.dom])) ?_
      refine Setoid.trans (Setoid.symm (compAr_assoc laws hdom hcIt)) ?_
      refine Setoid.trans (compAr_congr_right laws _ (F.tensorAr_idAr_assoc laws _ _ _)
        (by rw [cod_compAr hdom, hcIt])) ih

  /-- A layer after `a` is the composite of its boxes_and_offsets. -/
  theorem layer_equiv (l : Layer (Plumbing.ty S)) {a : Ar} (ha : D.cod a = F.obs l.dom.inside) :
      compAr a (F.layerAr l.inside) ≈ F.evalItems l.dom.inside l.boxes_and_offsets a := by
    rw [Layer.dom_inside] at ha ⊢
    have h := F.layer_items laws l.inside [] a ha
    refine Setoid.trans (compAr_congr_right laws a (Setoid.symm (unit_tensorAr laws _)) ?_) h
    rw [ha, dom_layerAr]

  /-- The image of a diagram is the composite of its boxes_and_offsets. -/
  theorem map_equiv (f : Diagram (Plumbing.ty S)) :
      (F.map f).val ≈ F.evalItems f.dom.inside f.itemList (idAr (F.mapTy f.dom)) := by
    rw [map_val]
    suffices ∀ (X : Ty S) (ls : List (Layer (Plumbing.ty S))),
        Cat.Composable (Layer.graph (Plumbing.ty S)) X ls →
        ∀ a : Ar, D.cod a = F.obs X.inside →
        ls.foldl (fun a l => compAr a (F.layerAr l.inside)) a
          ≈ F.evalItems X.inside (ls.flatMap Layer.boxes_and_offsets) a from
      this _ _ f.composable _ (cod_idAr _)
    intro X ls h
    induction ls generalizing X with
    | nil => intro a _; exact Setoid.refl a
    | cons l ls ih =>
      intro a ha
      obtain ⟨hX, h⟩ := h
      have hX : l.dom = X := hX
      subst hX
      rw [List.foldl_cons, List.flatMap_cons, evalItems_append, Layer.foldItems_items]
      have hl : D.cod a = D.dom (F.layerAr l.inside) := by rw [ha, dom_layerAr, Layer.dom_inside]
      have hcl : D.cod (compAr a (F.layerAr l.inside)) = F.obs l.cod.inside := by
        rw [cod_compAr hl, cod_layerAr, Layer.cod_inside]
      refine Setoid.trans (ih l.cod h _ hcl) (F.evalItems_congr laws (F.layer_equiv laws l ha) hcl
        (Diagram.fits_layers h))

  /-- A component between identities, with the identities as words. -/
  def whisk (L : List S.Ob) (f : Ar) (R : List S.Ob) : Ar :=
    tensorAr (idAr (F.obs L)) (tensorAr f (idAr (F.obs R)))

  /-- Two components on disjoint wires, `f1` left of `f0`, in either order:
  bifunctoriality in the model. -/
  theorem whisk_swap (A D1 M D0 R C1 C0 : List S.Ob) {f1 f0 : Ar}
      (h1d : D.dom f1 = F.obs D1) (h1c : D.cod f1 = F.obs C1)
      (h0d : D.dom f0 = F.obs D0) (h0c : D.cod f0 = F.obs C0) :
      compAr (F.whisk (A ++ (D1 ++ M)) f0 R) (F.whisk A f1 (M ++ (C0 ++ R)))
        ≈ compAr (F.whisk A f1 (M ++ (D0 ++ R))) (F.whisk (A ++ (C1 ++ M)) f0 R) := by
    let X := tensorAr (idAr (F.obs M)) (tensorAr f0 (idAr (F.obs R)))
    have hXd : D.dom X = F.obs (M ++ (D0 ++ R)) := by simp [X, h0d, obs_append]
    have hXc : D.cod X = F.obs (M ++ (C0 ++ R)) := by simp [X, h0c, obs_append]
    -- `L ⊗ f0 ⊗ R` with `L = A ++ (B ++ M)` is `A ⊗ (B ⊗ X)`
    have split (B : List S.Ob) : F.whisk (A ++ (B ++ M)) f0 R
        ≈ tensorAr (idAr (F.obs A)) (tensorAr (idAr (F.obs B)) X) :=
      Setoid.symm (Setoid.trans (tensorAr_congr laws (Setoid.refl _)
        (F.tensorAr_idAr_assoc laws B M _)) (F.tensorAr_idAr_assoc laws A (B ++ M) _))
    have lhs : compAr (tensorAr (idAr (F.obs D1)) X) (tensorAr f1 (idAr (F.obs (M ++ (C0 ++ R)))))
        ≈ tensorAr f1 X := by
      refine Setoid.trans (compAr_tensorAr laws (by simp [h1d]) (by simp [hXc])) ?_
      refine tensorAr_congr laws ?_ ?_
      · rw [← h1d]; exact id_compAr laws f1
      · rw [← hXc]; exact compAr_id laws X
    have rhs : compAr (tensorAr f1 (idAr (F.obs (M ++ (D0 ++ R))))) (tensorAr (idAr (F.obs C1)) X)
        ≈ tensorAr f1 X := by
      refine Setoid.trans (compAr_tensorAr laws (by simp [h1c]) (by simp [hXd])) ?_
      refine tensorAr_congr laws ?_ ?_
      · rw [← h1c]; exact compAr_id laws f1
      · rw [← hXd]; exact id_compAr laws X
    have hl : D.cod (tensorAr (idAr (F.obs D1)) X)
        = D.dom (tensorAr f1 (idAr (F.obs (M ++ (C0 ++ R))))) := by simp [h1d, hXc]
    have hr : D.cod (tensorAr f1 (idAr (F.obs (M ++ (D0 ++ R)))))
        = D.dom (tensorAr (idAr (F.obs C1)) X) := by simp [h1c, hXd]
    refine Setoid.trans (compAr_congr laws (split D1) (Setoid.refl _)
      (by simp [whisk, h0c, h1d, obs_append])) ?_
    refine Setoid.trans (Setoid.symm (tensorAr_idAr_compAr laws _ hl)) ?_
    refine Setoid.trans (tensorAr_congr laws (Setoid.refl _) (Setoid.trans lhs (Setoid.symm rhs))) ?_
    refine Setoid.trans (tensorAr_idAr_compAr laws _ hr) ?_
    exact compAr_congr laws (Setoid.refl _) (Setoid.symm (split C1))
      (by simp [whisk, h1c, h0d, obs_append, X])

  omit laws in
  theorem itemAr_eq (W : List S.Ob) (i : Diagram.Item (Plumbing.ty S)) :
      F.itemAr W i = F.whisk (W.take i.2) (F.componentAr i.1) (W.drop (i.2 + i.1.dom.length)) := rfl

  /-- Items swapped by a right interchanger evaluate to equivalent arrows. -/
  theorem evalItems_moveItems : ∀ (k : Nat) {W : List S.Ob} {I J : List (Diagram.Item (Plumbing.ty S))}
      {a : Ar}, D.cod a = F.obs W → Diagram.Fits W I → Diagram.moveItems I k = some J →
      F.evalItems W I a ≈ F.evalItems W J a
    | 0, W, (c0, o0) :: (c1, o1) :: R, J, a, ha, ⟨h0le, h0s, h1le, h1s, hR⟩, hm => by
      rw [Diagram.moveItems_zero] at hm
      split at hm
      case isFalse => cases hm
      rename_i hle
      cases hm
      simp only [Ty.length] at h0le h0s h1le h1s hle hR ⊢
      have hW : W = W.take o0 ++ ((W.drop o0).take c0.dom.inside.length
          ++ W.drop (o0 + c0.dom.inside.length)) := by
        rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
      rw [h0s] at hW
      have hW1 : replaceAt W o0 c0.dom.inside.length c0.cod.inside
          = W.take o0 ++ (c0.cod.inside ++ W.drop (o0 + c0.dom.inside.length)) := by
        simp only [replaceAt, List.append_assoc]
      have hdT : ((W.take o0).drop o1).take c1.dom.inside.length = c1.dom.inside := by
        have := h1s
        rw [hW1, List.drop_append_of_le_length (by simp; omega),
          List.take_append_of_le_length (by simp; omega)] at this
        exact this
      have hT : W.take o0 = W.take o1 ++ (((W.take o0).drop o1).take c1.dom.inside.length
          ++ (W.take o0).drop (o1 + c1.dom.inside.length)) := by
        rw [← List.drop_drop, List.take_append_drop]
        conv_rhs => rw [show W.take o1 = (W.take o0).take o1 by
          rw [List.take_take, Nat.min_eq_left (by omega)]]
        rw [List.take_append_drop]
      rw [hdT] at hT
      have hAl : (W.take o1).length = o1 := by simp; omega
      have hMl : ((W.take o0).drop (o1 + c1.dom.inside.length)).length
          = o0 - (o1 + c1.dom.inside.length) := by simp; omega
      generalize W.take o1 = A at hT hAl
      generalize (W.take o0).drop (o1 + c1.dom.inside.length) = M at hT hMl
      generalize W.drop (o0 + c0.dom.inside.length) = Rr at hW
      rw [hT] at hW
      subst hW
      obtain rfl : o1 = A.length := hAl.symm
      obtain rfl : o0 = A.length + (c1.dom.inside.length + M.length) := by omega
      have ho : A.length + (c1.dom.inside.length + M.length) + c1.cod.inside.length
          - c1.dom.inside.length = A.length + (c1.cod.inside.length + M.length) := by omega
      simp only [evalItems, itemAr_eq, Ty.length, ho] at hR ⊢
      simp only [take_swap, drop_swap, replaceAt_swap_right, take_swap_left, drop_swap_left,
        replaceAt_swap_left] at hR ⊢
      have h1d := F.dom_componentAr c1
      have h1c := F.cod_componentAr c1
      have h0d := F.dom_componentAr c0
      have h0c := F.cod_componentAr c0
      have hw0 : D.cod a = D.dom (F.whisk (A ++ (c1.dom.inside ++ M)) (F.componentAr c0) Rr) := by
        simp [whisk, ha, h0d, obs_append]
      have hw1 : D.cod (F.whisk (A ++ (c1.dom.inside ++ M)) (F.componentAr c0) Rr)
          = D.dom (F.whisk A (F.componentAr c1) (M ++ (c0.cod.inside ++ Rr))) := by
        simp [whisk, h0c, h1d, obs_append]
      have hw1' : D.cod a = D.dom (F.whisk A (F.componentAr c1) (M ++ (c0.dom.inside ++ Rr))) := by
        simp [whisk, ha, h1d, obs_append]
      have hw0' : D.cod (F.whisk A (F.componentAr c1) (M ++ (c0.dom.inside ++ Rr)))
          = D.dom (F.whisk (A ++ (c1.cod.inside ++ M)) (F.componentAr c0) Rr) := by
        simp [whisk, h1c, h0d, obs_append]
      refine F.evalItems_congr laws ?_ ?_ hR
      · refine Setoid.trans (compAr_assoc laws hw0 hw1) (Setoid.trans ?_
          (Setoid.symm (compAr_assoc laws hw1' hw0')))
        refine compAr_congr_right laws a (F.whisk_swap laws A c1.dom.inside M c0.dom.inside Rr
          c1.cod.inside c0.cod.inside h1d h1c h0d h0c) ?_
        rw [dom_compAr hw1]; exact hw0
      · rw [cod_compAr ((cod_compAr hw0).trans hw1)]
        simp [whisk, h1c, obs_append]
    | 0, _, [], _, _, _, _, hm => by simp [Diagram.moveItems] at hm
    | 0, _, [_], _, _, _, _, hm => by simp [Diagram.moveItems] at hm
    | k + 1, W, [], J, a, _, _, hm => by simp [Diagram.moveItems] at hm
    | k + 1, W, i :: I, J, a, ha, ⟨_, hs, hI⟩, hm => by
      have e := Diagram.moveItems_append [i] I k
      rw [show [i].length + k = k + 1 by simp [Nat.add_comm], List.singleton_append, hm] at e
      obtain ⟨J', hJ', rfl⟩ : ∃ J', Diagram.moveItems I k = some J' ∧ J = i :: J' := by
        cases h : Diagram.moveItems I k with
        | none => rw [h] at e; cases e
        | some J' => rw [h] at e; exact ⟨J', rfl, by simpa using e⟩
      have hc : D.cod a = D.dom (F.itemAr W i) := ha.trans (F.dom_itemAr hs).symm
      show F.evalItems _ I (compAr a (F.itemAr W i)) ≈ F.evalItems _ J' (compAr a (F.itemAr W i))
      exact evalItems_moveItems k ((cod_compAr hc).trans (F.cod_itemAr W i)) hI hJ'

  /-- Items evaluated on `W ++ V` are those evaluated on `W`, tensored with `V`. -/
  theorem evalItems_whiskerRight (V : List S.Ob) : ∀ {W : List S.Ob}
      {I : List (Diagram.Item (Plumbing.ty S))} {a b : Ar}, D.cod a = F.obs W → Diagram.Fits W I →
      b ≈ tensorAr a (idAr (F.obs V)) →
      F.evalItems (W ++ V) I b ≈ tensorAr (F.evalItems W I a) (idAr (F.obs V))
    | _, [], _, _, _, _, hb => hb
    | W, (c, o) :: I, a, b, ha, ⟨hle, hs, hI⟩, hb => by
      obtain ⟨⟨-, hs', -⟩, -⟩ := Diagram.fits_append_right V (W := W) (I := (c, o) :: I) ⟨hle, hs, hI⟩
      have hd : D.dom (F.itemAr W (c, o)) = F.obs W := F.dom_itemAr hs
      have hc : D.cod a = D.dom (F.itemAr W (c, o)) := ha.trans hd.symm
      have hit : F.itemAr (W ++ V) (c, o) ≈ tensorAr (F.itemAr W (c, o)) (idAr (F.obs V)) := by
        rw [itemAr_eq, itemAr_eq]
        simp only
        rw [List.take_append_of_le_length (by simp only [Ty.length] at hle ⊢; omega),
          List.drop_append_of_le_length (by simpa only [Ty.length] using hle)]
        refine Setoid.trans (tensorAr_congr laws (Setoid.refl _) (tensorAr_congr laws
          (Setoid.refl _) (Setoid.symm (F.idAr_append laws _ _)))) ?_
        refine Setoid.trans (tensorAr_congr laws (Setoid.refl _)
          (Setoid.symm (tensorAr_assoc laws _ _ _))) ?_
        exact Setoid.symm (tensorAr_assoc laws _ _ _)
      have hbd : D.cod b = D.dom (F.itemAr (W ++ V) (c, o)) := by
        rw [cod_eq_of_equiv hb, F.dom_itemAr hs', cod_tensorAr, cod_idAr, ha, obs_append]
      show F.evalItems (replaceAt (W ++ V) o c.dom.length c.cod.inside) I
        (compAr b (F.itemAr (W ++ V) (c, o))) ≈ _
      rw [Diagram.replaceAt_append_right hle]
      refine evalItems_whiskerRight V ((cod_compAr hc).trans (F.cod_itemAr W _)) hI ?_
      refine Setoid.trans (compAr_congr laws hb hit hbd) ?_
      refine Setoid.trans (compAr_tensorAr laws hc (by simp)) ?_
      exact tensorAr_congr laws (Setoid.refl _) (by simpa using id_compAr laws (idAr (F.obs V)))

  /-- Items shifted past `U` evaluated on `U ++ W` are those evaluated on `W`,
  tensored on the left with `U`, after any arrow `x`. -/
  theorem evalItems_whiskerLeft (U : List S.Ob) : ∀ {W : List S.Ob}
      {I : List (Diagram.Item (Plumbing.ty S))} {a b x : Ar}, D.cod a = F.obs W →
      Diagram.Fits W I → D.cod x = D.tensorOb (F.obs U) (D.dom a) →
      b ≈ compAr x (tensorAr (idAr (F.obs U)) a) →
      F.evalItems (U ++ W) (I.map fun i => (i.1, i.2 + U.length)) b
        ≈ compAr x (tensorAr (idAr (F.obs U)) (F.evalItems W I a))
    | _, [], _, _, _, _, _, _, hb => hb
    | W, (c, o) :: I, a, b, x, ha, ⟨hle, hs, hI⟩, hx, hb => by
      obtain ⟨⟨-, hs', -⟩, -⟩ := Diagram.fits_append_left U (W := W) (I := (c, o) :: I) ⟨hle, hs, hI⟩
      have hd : D.dom (F.itemAr W (c, o)) = F.obs W := F.dom_itemAr hs
      have hc : D.cod a = D.dom (F.itemAr W (c, o)) := ha.trans hd.symm
      have hit : F.itemAr (U ++ W) (c, o + U.length)
          ≈ tensorAr (idAr (F.obs U)) (F.itemAr W (c, o)) := by
        rw [itemAr_eq, itemAr_eq]
        simp only
        rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel,
          List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
          show o + U.length + c.dom.length - U.length = o + c.dom.length by omega]
        exact Setoid.symm (F.tensorAr_idAr_assoc laws _ _ _)
      have hxa : D.cod x = D.dom (tensorAr (idAr (F.obs U)) a) := by simp [hx]
      have hai : D.cod (tensorAr (idAr (F.obs U)) a)
          = D.dom (tensorAr (idAr (F.obs U)) (F.itemAr W (c, o))) := by simp [hc]
      have hbd : D.cod b = D.dom (F.itemAr (U ++ W) (c, o + U.length)) := by
        rw [cod_eq_of_equiv hb, cod_compAr hxa, F.dom_itemAr hs', cod_tensorAr, cod_idAr, ha,
          obs_append]
      show F.evalItems (replaceAt (U ++ W) (o + U.length) c.dom.length c.cod.inside)
        (I.map fun i => (i.1, i.2 + U.length)) (compAr b (F.itemAr (U ++ W) (c, o + U.length))) ≈ _
      rw [Diagram.replaceAt_append_left]
      refine evalItems_whiskerLeft U ((cod_compAr hc).trans (F.cod_itemAr W _)) hI
        (by rw [dom_compAr hc]; exact hx) ?_
      refine Setoid.trans (compAr_congr laws hb hit hbd) ?_
      refine Setoid.trans (compAr_assoc laws hxa hai) ?_
      exact compAr_congr_right laws x (Setoid.symm (tensorAr_idAr_compAr laws _ hc))
        (hxa.trans (dom_compAr hai).symm)

  /-- `map_equiv` on any word equal to the domain. -/
  theorem map_equiv_of_dom (f : Diagram (Plumbing.ty S)) {W : List S.Ob} (hW : f.dom.inside = W) :
      (F.map f).val ≈ F.evalItems W f.itemList (idAr (F.obs W)) := by
    subst hW; exact F.map_equiv laws f

  /-- Staircases related by right interchangers evaluate to equivalent arrows. -/
  theorem evalItems_eqvGen {x y : Diagram (Plumbing.ty S)} (h : Relation.EqvGen Diagram.Move x y) :
      x.dom = y.dom ∧ ∀ {a : Ar}, D.cod a = F.obs x.dom.inside →
        F.evalItems x.dom.inside x.itemList a ≈ F.evalItems y.dom.inside y.itemList a := by
    induction h with
    | rel x y hxy =>
      obtain ⟨k, hk⟩ := hxy
      have hd := (Diagram.Move.boundary ⟨k, hk⟩).2
      refine ⟨hd.symm, fun ha => ?_⟩
      rw [hd]
      exact F.evalItems_moveItems laws k ha (Diagram.fits_itemList x) (Diagram.moveAt?_itemList hk)
    | refl => exact ⟨rfl, fun _ => Setoid.refl _⟩
    | symm x y _ ih =>
      refine ⟨ih.1.symm, fun ha => Setoid.symm (ih.2 (ha.trans (by rw [ih.1])))⟩
    | trans x y z _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun ha => Setoid.trans (ih.2 ha) (ih'.2 (ha.trans (by rw [ih.1])))⟩

  /-- InterchangeEquation diagrams have equivalent images. -/
  theorem map_respects {f g : Diagram (Plumbing.ty S)} (h : f ≈ g) : (F.map f).val ≈ (F.map g).val := by
    have hfs := (Diagram.boundary_of_equiv (Diagram.equiv_staircase f)).1
    have hgs := (Diagram.boundary_of_equiv (Diagram.equiv_staircase g)).1
    have hd := (Diagram.boundary_of_equiv h).1
    obtain ⟨-, e⟩ := F.evalItems_eqvGen laws (Diagram.eqvGen_move h)
    have e := @e (idAr (F.mapTy f.dom)) (by rw [cod_idAr, ← hfs]; rfl)
    rw [Diagram.itemList_staircase, Diagram.itemList_staircase, ← hfs, ← hgs, ← hd] at e
    exact Setoid.trans (F.map_equiv laws f) (Setoid.trans e (Setoid.symm
      (F.map_equiv_of_dom laws g (by rw [← hd]))))

  omit laws in
  theorem map_id_val (X : Ty S) : (F.map (Diagram.id X)).val = idAr (F.mapTy X) := by
    rw [map_val]; rfl

  /-- The image of a composite is the composite of the images. -/
  theorem map_comp_equiv (f g : Diagram (Plumbing.ty S)) (h : f.cod = g.dom) :
      (F.map (Diagram.comp f g h)).val ≈ compAr (F.map f).val (F.map g).val := by
    have hid : D.cod (idAr (F.mapTy f.dom)) = F.obs f.dom.inside := cod_idAr _
    have hfc := (F.boundary_evalItems hid (Diagram.fits_itemList f)).2
    rw [Diagram.foldItems_itemList] at hfc
    have hg : Diagram.Fits f.cod.inside g.itemList := h ▸ Diagram.fits_itemList g
    refine Setoid.trans (F.map_equiv_of_dom laws _ (W := f.dom.inside) rfl) ?_
    rw [Diagram.itemList_comp, evalItems_append, Diagram.foldItems_itemList]
    refine Setoid.trans (F.evalItems_acc laws hfc hg) ?_
    refine compAr_congr laws (Setoid.symm (F.map_equiv laws f))
      (Setoid.symm (F.map_equiv_of_dom laws g (by rw [← h]))) ?_
    refine hfc.trans ?_
    rw [(F.boundary_evalItems (cod_idAr _) hg).1, dom_idAr]

  /-- The image of a tensor is the tensor of the images. -/
  theorem map_tensor_equiv (f g : Diagram (Plumbing.ty S)) :
      (F.map (Diagram.tensor f g)).val ≈ tensorAr (F.map f).val (F.map g).val := by
    have hf := Diagram.fits_itemList f
    have hg := Diagram.fits_itemList g
    have hfd : D.cod (F.map f).val = F.obs f.cod.inside := (F.map f).property.2
    have hgd : D.dom (F.map g).val = F.obs g.dom.inside := (F.map g).property.1
    let x := tensorAr (F.map f).val (idAr (F.obs g.dom.inside))
    have hcx : D.cod x = D.tensorOb (F.obs f.cod.inside) (F.obs g.dom.inside) := by simp [x, hfd]
    refine Setoid.trans (F.map_equiv_of_dom laws _
      (W := f.dom.inside ++ g.dom.inside) (by rw [Diagram.dom_tensor, Ty.tensor_inside])) ?_
    rw [Diagram.itemList_tensor, evalItems_append, (Diagram.fits_append_right g.dom.inside hf).2,
      Diagram.foldItems_itemList]
    have hA : F.evalItems (f.dom.inside ++ g.dom.inside) f.itemList
        (idAr (F.obs (f.dom.inside ++ g.dom.inside))) ≈ x :=
      Setoid.trans (F.evalItems_whiskerRight laws g.dom.inside (a := idAr (F.obs f.dom.inside))
        (cod_idAr _) hf (Setoid.symm (F.idAr_append laws _ _)))
        (tensorAr_congr laws (Setoid.symm (F.map_equiv laws f)) (Setoid.refl _))
    have hxid : x ≈ compAr x (tensorAr (idAr (F.obs f.cod.inside)) (idAr (F.obs g.dom.inside))) := by
      have e := compAr_id laws x
      rw [hcx] at e
      exact Setoid.symm (Setoid.trans (compAr_congr_right laws x (tensorAr_idAr laws _ _)
        (by simp [hcx])) e)
    refine Setoid.trans (F.evalItems_whiskerLeft laws f.cod.inside (W := g.dom.inside)
      (a := idAr (F.obs g.dom.inside)) (x := x) (cod_idAr _) hg (by simp [hcx])
      (Setoid.trans hA hxid)) ?_
    have e := tensorAr_eq_comp laws (F.map f).val (F.map g).val
    rw [hgd, hfd] at e
    refine Setoid.trans (compAr_congr_right laws x (tensorAr_congr laws (Setoid.refl _)
      (Setoid.symm (F.map_equiv laws g)))
      (by simp [hcx, (F.boundary_evalItems (cod_idAr _) hg).1])) (Setoid.symm e)

  end Raw

  variable {Ob Ar : Type}

  /-- Package the evaluator with every generated preservation obligation,
  using the target model's chosen relation, including for semantic targets. -/
  def toModel [DecidableEq S.Ob] (D : ABC.MonoidalCategory.Model Ob Ar)
      (laws : D.Laws) (F : @Functor S Ob Ar D.toMonoidalCategory) :
      (Diagram.model (P := Plumbing.ty S)).Functor D where
    ob := F.mapTy
    map f := (F.map f.val).cast (congrArg F.mapTy f.property.1)
      (congrArg F.mapTy f.property.2)
    respects _ _ h := F.map_respects laws h
    map_id X := by
      show (F.map (Diagram.id X)).val ≈ ABC.MonoidalCategory.Model.idAr (F.mapTy X)
      rw [map_id_val]
    map_comp _ _ _ f g := by
      refine Setoid.trans (F.map_comp_equiv laws f.val g.val
        (f.property.2.trans g.property.1.symm)) ?_
      rw [ABC.MonoidalCategory.Model.comp_val]; exact Setoid.refl _
    map_tensor _ _ _ _ f g := by
      refine Setoid.trans (F.map_tensor_equiv laws f.val g.val) ?_
      rw [ABC.MonoidalCategory.Model.tensor_val]; exact Setoid.refl _
    ob_tensorOb := F.mapTy_tensor
    ob_unitOb := rfl


  /-! ## Uniqueness

  A functor from diagrams on wires to a lawful model is determined, up to the
  model's relation, by where it sends the generating objects and the boxes:
  every diagram is interchangeable with the composite of its boxes_and_offsets, each a box
  between identities, and a model functor preserves composites, tensors and
  identities up to the relation. -/

  section Unique

  open ABC.MonoidalCategory.Model
  open CategoryTheory.ArrowBoundary (Hom)

  variable [DecidableEq S.Ob] [D : ABC.MonoidalCategory.Model Ob Ar]
    (K : (Diagram.model (P := Plumbing.ty S)).Functor D) (F : Functor S Ob Ar)

  omit [DecidableEq S.Ob] in
  theorem dom_box_inside (b : S.Box) : (Diagram.box (P := P) b).dom.inside = S.dom b := by
    simp [Diagram.box, Diagram.dom, Cat.Arrow.box, Layer.dom, Layer.box, Layer.Component.dom]

  omit [DecidableEq S.Ob] in
  theorem cod_box_inside (b : S.Box) : (Diagram.box (P := P) b).cod.inside = S.cod b := by
    simp [Diagram.box, Diagram.cod, Cat.Arrow.box, Cat.Arrow.cod, Cat.codFrom, Layer.cod,
      Layer.box, Layer.Component.cod]

  /-- The image of a box is the arrow it is sent to. -/
  theorem map_box_equiv (laws : D.Laws) (b : S.Box) : (F.map (Diagram.box b)).val ≈ (F.ar b).val := by
    rw [map_val]
    show compAr (idAr (F.mapTy (Diagram.box b).dom)) (tensorAr (F.ar b).val (idAr D.unitOb)) ≈ _
    have e := tensorAr_unit laws (F.ar b).val
    have hd : F.mapTy (Diagram.box (P := Plumbing.ty S) b).dom
        = D.dom (tensorAr (F.ar b).val (idAr D.unitOb)) := by
      rw [dom_eq_of_equiv e, (F.ar b).property.1, mapTy_eq, dom_box_inside]; rfl
    rw [hd]; exact Setoid.trans (id_compAr laws _) e

  /-- The image of a diagram under a model functor, as a raw arrow. -/
  def mapRaw (f : Diagram (Plumbing.ty S)) : Ar := (K.map (A := f.dom) (B := f.cod) ⟨f, rfl, rfl⟩).val

  theorem map_val_eq {A B : Ty S}
      (f : Hom (Diagram.model (P := Plumbing.ty S)).toArrowBoundary A B) :
      (K.map f).val = mapRaw K f.val := by
    obtain ⟨f, rfl, rfl⟩ := f; rfl

  theorem dom_mapRaw (f : Diagram (Plumbing.ty S)) : D.dom (mapRaw K f) = K.ob f.dom :=
    (K.map _).property.1

  theorem cod_mapRaw (f : Diagram (Plumbing.ty S)) : D.cod (mapRaw K f) = K.ob f.cod :=
    (K.map _).property.2

  theorem mapRaw_respects {f g : Diagram (Plumbing.ty S)} (h : f ≈ g) :
      mapRaw K f ≈ mapRaw K g := by
    obtain ⟨hd, hc⟩ := Diagram.boundary_of_equiv h
    have := K.respects (A := f.dom) (B := f.cod) ⟨f, rfl, rfl⟩ ⟨g, hd.symm, hc.symm⟩ h
    have e := map_val_eq K (⟨g, hd.symm, hc.symm⟩ : Hom _ f.dom f.cod)
    rw [← e]; exact this

  theorem mapRaw_comp (f g : Diagram (Plumbing.ty S)) (h : f.cod = g.dom) :
      mapRaw K (Diagram.comp f g h) ≈ compAr (mapRaw K f) (mapRaw K g) := by
    have := K.map_comp _ _ _ (⟨f, rfl, rfl⟩ : Hom _ f.dom f.cod) (⟨g, h.symm, rfl⟩ : Hom _ f.cod g.cod)
    rw [comp_val (D := D)] at this
    simp only [map_val_eq] at this
    exact this

  theorem mapRaw_tensor (f g : Diagram (Plumbing.ty S)) :
      mapRaw K (Diagram.tensor f g) ≈ tensorAr (mapRaw K f) (mapRaw K g) := by
    have := K.map_tensor _ _ _ _ (⟨f, rfl, rfl⟩ : Hom _ f.dom f.cod)
      (⟨g, rfl, rfl⟩ : Hom _ g.dom g.cod)
    rw [tensor_val (D := D)] at this
    simp only [map_val_eq] at this
    exact this

  theorem mapRaw_id (X : Ty S) : mapRaw K (Diagram.id X) ≈ idAr (K.ob X) := K.map_id X

  /-- A model functor is determined on objects by the generating objects. -/
  theorem ob_eq (hob : ∀ x, K.ob (Ty.ofList [x]) = F.ob x) (X : Ty S) : K.ob X = F.mapTy X := by
    rw [← Ty.ofList_self X]
    generalize X.inside = xs
    induction xs with
    | nil => exact K.ob_unitOb
    | cons x xs ih =>
      have := K.ob_tensorOb (Ty.ofList [x]) (Ty.ofList xs)
      rw [hob, ih] at this
      exact this

  /-- A model functor that agrees with `F` on the generators evaluates every
  diagram to the composite of its boxes_and_offsets. -/
  theorem evalItems_unique (laws : D.Laws) (hob : ∀ x, K.ob (Ty.ofList [x]) = F.ob x)
      (hbox : ∀ b, mapRaw K (Diagram.box b) ≈ (F.ar b).val) :
      ∀ (I : List (Diagram.Item (Plumbing.ty S))) (f : Diagram (Plumbing.ty S)) {a : Ar},
        f.itemList = I → D.cod a = F.obs f.dom.inside →
        compAr a (mapRaw K f) ≈ F.evalItems f.dom.inside I a
    | [], f, a, hI, ha => by
      have he : f ≈ Diagram.id f.dom := Diagram.equiv_of_itemList_eq rfl hI
      have hdom : D.cod a = D.dom (mapRaw K f) := by rw [dom_mapRaw, ob_eq K F hob]; exact ha
      show _ ≈ a
      refine Setoid.trans (compAr_congr_right laws a
        (Setoid.trans (mapRaw_respects K he) (mapRaw_id K _)) hdom) ?_
      have e := compAr_id laws a
      rw [ha] at e
      rw [ob_eq K F hob]; exact e
    | (c, o) :: J, f, a, hI, ha => by
      have hfit := Diagram.fits_itemList f
      rw [hI] at hfit
      obtain ⟨hle, hs, hJ⟩ := hfit
      obtain ⟨b, hb⟩ := Diagram.isBox_of_mem_itemList (f := f) (i := (c, o)) (hI ▸ List.mem_cons_self)
      simp only at hb
      subst hb
      have hboxJ : ∀ i ∈ J, ∃ b, i.1 = .box b := fun i hi =>
        Diagram.isBox_of_mem_itemList (hI ▸ List.mem_cons_of_mem _ hi)
      simp only [Layer.Component.dom, Layer.Component.cod, Ty.length, Ty.ofList_inside] at hle hs hJ
      generalize hW : f.dom.inside = W at hle hs hJ ha
      let L := W.take o
      let R := W.drop (o + (S.dom b).length)
      let d1 : Diagram (Plumbing.ty S) := Diagram.tensor
        (Diagram.tensor (Diagram.id (Ty.ofList L)) (Diagram.box b)) (Diagram.id (Ty.ofList R))
      have hrep := replaceAt_take_drop W o (S.dom b).length
      rw [hs] at hrep
      have hd1dom : d1.dom = f.dom := Ty.ext_inside (by
        simp only [d1, Diagram.dom_tensor, Ty.tensor_inside, dom_box_inside, hW]
        exact hrep)
      have hd1cod : d1.cod.inside = replaceAt W o (S.dom b).length (S.cod b) := by
        simp only [d1, Diagram.cod_tensor, Ty.tensor_inside, cod_box_inside]; rfl
      have hJ' : Diagram.Fits d1.cod.inside J := hd1cod ▸ hJ
      have hdec : (Diagram.decode? d1.cod J).isSome = true :=
        Diagram.decode?_isSome_of_fits hJ' fun i hi => by
          obtain ⟨b, hb⟩ := hboxJ i hi; rw [hb]; rfl
      let f' := Diagram.decode d1.cod J hdec
      have hspec := Diagram.decode?_spec (Option.some_get hdec).symm
      have hf'boxes_and_offsets : f'.itemList = J := Diagram.flatMap_decode?_go hspec.2.1 hJ' hboxJ
      have hf'dom : f'.dom = d1.cod := hspec.1
      have hcomp : d1.cod = f'.dom := hf'dom.symm
      have hle' : (W.take o).length = o := by simp; omega
      have hd1items : d1.itemList = [(.box b, o)] := by
        simp only [d1, Diagram.itemList_tensor]
        simp [Diagram.itemList, Diagram.id, Diagram.box, Cat.Arrow.id, Cat.Arrow.box, Layer.boxes_and_offsets,
          Layer.box, Layer.itemsFrom, Layer.Component.isWires, Diagram.shiftItems, Diagram.cod_tensor,
          Ty.length, L, hle', Diagram.inside, Diagram.cod, Cat.Arrow.cod, Cat.codFrom]
      have hf : f ≈ Diagram.comp d1 f' hcomp :=
        Diagram.equiv_of_itemList_eq hd1dom.symm
          (by rw [Diagram.itemList_comp, hd1items, hf'boxes_and_offsets, hI]; rfl)
      have hit : mapRaw K d1 ≈ F.itemAr W (.box b, o) := by
        refine Setoid.trans (mapRaw_tensor K _ _) ?_
        refine Setoid.trans (tensorAr_congr laws (Setoid.trans (mapRaw_tensor K _ _)
          (tensorAr_congr laws (mapRaw_id K _) (hbox b))) (mapRaw_id K _)) ?_
        rw [ob_eq K F hob, ob_eq K F hob]
        exact tensorAr_assoc laws _ _ _
      have hdomf : D.cod a = D.dom (mapRaw K f) := by
        rw [dom_mapRaw, ob_eq K F hob, mapTy_eq, hW]; exact ha
      have hd1 : D.cod a = D.dom (mapRaw K d1) := by
        rw [dom_mapRaw, ob_eq K F hob, hd1dom, mapTy_eq, hW]; exact ha
      have hd1f' : D.cod (mapRaw K d1) = D.dom (mapRaw K f') := by
        rw [cod_mapRaw, dom_mapRaw, hcomp]
      have hits : D.cod a = D.dom (F.itemAr W (.box b, o)) :=
        ha.trans (F.dom_itemAr (i := (.box b, o)) hs).symm
      have hcod : D.cod (compAr a (F.itemAr W (.box b, o))) = F.obs f'.dom.inside := by
        rw [cod_compAr hits, F.cod_itemAr, hf'dom, hd1cod]; rfl
      have ih := evalItems_unique laws hob hbox J f' hf'boxes_and_offsets hcod
      rw [hf'dom, hd1cod] at ih
      show _ ≈ F.evalItems (replaceAt W o (S.dom b).length (S.cod b)) J
        (compAr a (F.itemAr W (.box b, o)))
      refine Setoid.trans (compAr_congr_right laws a (Setoid.trans (mapRaw_respects K hf)
        (mapRaw_comp K d1 f' hcomp)) hdomf) ?_
      refine Setoid.trans (Setoid.symm (compAr_assoc laws hd1 hd1f')) ?_
      refine Setoid.trans (compAr_congr_left laws _ (compAr_congr_right laws a hit hd1)
        (by rw [cod_compAr hd1]; exact hd1f')) ?_
      exact ih

  /-- A model functor that agrees with `F` on the generators agrees with the
  evaluation of `F` on every diagram, up to the model's relation. -/
  theorem mapRaw_unique (laws : D.Laws) (hob : ∀ x, K.ob (Ty.ofList [x]) = F.ob x)
      (hbox : ∀ b, mapRaw K (Diagram.box b) ≈ (F.ar b).val) (f : Diagram (Plumbing.ty S)) :
      mapRaw K f ≈ (F.map f).val := by
    have e := evalItems_unique K F laws hob hbox f.itemList f (a := idAr (F.mapTy f.dom)) rfl
      (cod_idAr _)
    have e' := id_compAr laws (mapRaw K f)
    rw [dom_mapRaw, ob_eq K F hob] at e'
    exact Setoid.trans (Setoid.symm e') (Setoid.trans e (Setoid.symm (F.map_equiv laws f)))

  end Unique

end Functor
end DisCoLean.Monoidal
