import DisCoLean.Monoidal.Layer

/-! # The common free diagram implementation, parameterised by plumbing -/

namespace DisCoLean.Monoidal

variable {S : Signature} {P : Plumbing S}

/-- Every finite free level is a path of its normalised layers. -/
def Diagram (P : Plumbing S) := Cat.Arrow (Layer.graph P)

namespace Diagram

  def dom (f : Diagram P) : Ty S := Cat.Arrow.dom f
  def cod (f : Diagram P) : Ty S := Cat.Arrow.cod f
  def inside (f : Diagram P) : List (Layer P) := Cat.Arrow.inside f
  def id (X : Ty S) : Diagram P := Cat.Arrow.id X
  def length (f : Diagram P) : Nat := f.inside.length
  def box (b : S.Box) : Diagram P := Cat.Arrow.box (Layer.box b)

  def plumbing (p : P.Ar) (h : p ≠ P.id (P.dom p) := by typecheck) : Diagram P :=
    Cat.Arrow.box (Layer.plumbing p h)

  def comp (f g : Diagram P) (h : f.cod = g.dom := by typecheck) : Diagram P :=
    Cat.Arrow.comp (G := Layer.graph P) f g h

  def boundary : CategoryTheory.ArrowBoundary (Ty S) (Diagram P) := ⟨dom, cod⟩

  /-- Layers whiskered one at a time compose, from the whiskered domain to
  the whiskered codomain. -/
  theorem composable_map {F : Ty S → Ty S} (w : Layer P → Layer P)
      (hdom : ∀ l, (w l).dom = F l.dom) (hcod : ∀ l, (w l).cod = F l.cod) :
      ∀ {Y : Ty S} {ls : List (Layer P)}, Cat.Composable (Layer.graph P) Y ls →
        Cat.Composable (Layer.graph P) (F Y) (ls.map w) ∧
          Cat.codFrom (Layer.graph P) (F Y) (ls.map w) = F (Cat.codFrom (Layer.graph P) Y ls)
    | _, [], _ => ⟨trivial, rfl⟩
    | _, l :: _, ⟨hd, hc⟩ => by
      obtain ⟨ih1, ih2⟩ := composable_map w hdom hcod hc
      refine ⟨⟨(hdom l).trans (congrArg F hd), ?_⟩, ?_⟩
      · change Cat.Composable (Layer.graph P) (w l).cod _; rw [hcod]; exact ih1
      · change Cat.codFrom (Layer.graph P) (w l).cod _ = _; rw [hcod]; exact ih2

  /-- `X @ f`: each layer whiskered, as `Diagram.tensor` does. No layer is
  dropped, since whiskering keeps a layer one. -/
  def whiskerLeft (X : Ty S) (f : Diagram P) :
      CategoryTheory.ArrowBoundary.Hom (boundary (P := P)) (X.tensor f.dom) (X.tensor f.cod) :=
    have h := composable_map (fun l => (Layer.whiskerLeft X l).val)
      (fun l => (Layer.whiskerLeft X l).property.1) (fun l => (Layer.whiskerLeft X l).property.2)
      f.composable
    ⟨⟨X.tensor f.dom, f.inside.map fun l => (Layer.whiskerLeft X l).val, h.1⟩, rfl, h.2⟩

  /-- `f @ X`. -/
  def whiskerRight (f : Diagram P) (X : Ty S) :
      CategoryTheory.ArrowBoundary.Hom (boundary (P := P)) (f.dom.tensor X) (f.cod.tensor X) :=
    have h := composable_map (F := (Ty.tensor · X)) (fun l => (Layer.whiskerRight l X).val)
      (fun l => (Layer.whiskerRight l X).property.1) (fun l => (Layer.whiskerRight l X).property.2)
      f.composable
    ⟨⟨f.dom.tensor X, f.inside.map fun l => (Layer.whiskerRight l X).val, h.1⟩, rfl, h.2⟩

  /-- Python's biased tensor, with composability supplied by the two homs. -/
  def tensor (f g : Diagram P) : Diagram P :=
    let first := whiskerRight f g.dom
    let second := whiskerLeft f.cod g
    comp first.val second.val (first.property.2.trans second.property.1.symm)

  theorem dom_tensor (f g : Diagram P) : (tensor f g).dom = f.dom.tensor g.dom := rfl

  theorem cod_tensor (f g : Diagram P) : (tensor f g).cod = f.cod.tensor g.cod :=
    (Cat.Arrow.cod_comp _ _ ((whiskerRight f g.dom).property.2.trans
      (whiskerLeft f.cod g).property.1.symm)).trans (whiskerLeft f.cod g).property.2

  def foliation (f : Diagram P) : Diagram P := sorry

  instance [DecidableEq S.Ob] [DecidableEq S.Box] : DecidableEq (Diagram P) :=
    inferInstanceAs (DecidableEq (Cat.Arrow (Layer.graph P)))

end Diagram


namespace Diagram

  instance category : ABC.MonoidalCategory (Ty S) (Diagram P) where
    dom := dom
    cod := cod
    id X := ⟨id X, rfl, rfl⟩
    comp f g := ⟨comp f.val g.val (f.property.2.trans g.property.1.symm),
      f.property.1, (Cat.Arrow.cod_comp _ _ _).trans g.property.2⟩
    tensor {A B C D} f g := ⟨tensor f.val g.val, by
      have hf : f.val.dom = A ∧ f.val.cod = B := f.property
      have hg : g.val.dom = C ∧ g.val.cod = D := g.property
      exact ⟨(dom_tensor _ _).trans (by rw [hf.1, hg.1]),
        (cod_tensor _ _).trans (by rw [hf.2, hg.2])⟩⟩
    tensorOb := Ty.tensor
    unitOb := Ty.unit
    tensorOb_assoc := Ty.tensor_assoc
    unitOb_tensor := Ty.unit_tensor
    tensorOb_unit := Ty.tensor_unit

end Diagram
end DisCoLean.Monoidal
