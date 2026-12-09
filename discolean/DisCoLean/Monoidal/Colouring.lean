import DisCoLean.Monoidal.Diagram
import DisCoLean.ABC.Model
import DisCoLean.Mathlib.CategoryTheory.TwoCategory.Unindexed

/-!
# Regions, wires and boxes

Colouring equips an existing signature with its lower-dimensional boundaries.
Types reuse `Cat.Arrow`; layers reuse the existing component word and checks,
adding only a starting region and composability. Vertical diagrams are again
`Cat.Arrow`, not a new inductive syntax. The singleton colouring forgets back
to the ordinary implementation. No quotient or object setoid is introduced.
-/

namespace DisCoLean.Monoidal

/-- Lower-dimensional boundaries of the generators. Scalar generators have
a specified region too: their empty input alone cannot determine it. -/
structure Colouring (S : Signature) where
  Region : Type
  source : S.Ob → Region
  target : S.Ob → Region
  boxRegion : S.Box → Region
  domTyped : ∀ b, Cat.Composable ⟨Region, S.Ob, source, target⟩
    (boxRegion b) (S.dom b)
  codTyped : ∀ b, Cat.Composable ⟨Region, S.Ob, source, target⟩
    (boxRegion b) (S.cod b)
  parallel : ∀ b, Cat.codFrom ⟨Region, S.Ob, source, target⟩ (boxRegion b) (S.dom b) =
    Cat.codFrom ⟨Region, S.Ob, source, target⟩ (boxRegion b) (S.cod b)

namespace Colouring

  variable {S : Signature} (C : Colouring S)

  abbrev wireGraph : Cat.Graph := ⟨C.Region, S.Ob, C.source, C.target⟩

  /-- Objects are morphisms of the region category, including a distinct empty
  path at each region. They are compared by literal equality. -/
  def Ty := Cat.Arrow C.wireGraph

  instance [DecidableEq C.Region] [DecidableEq S.Ob] : DecidableEq C.Ty :=
    inferInstanceAs (DecidableEq (Cat.Arrow C.wireGraph))

  instance objectCategory : ABC.Category C.Region C.Ty :=
    inferInstanceAs (ABC.Category C.Region (Cat.Arrow C.wireGraph))

  def Ty.forget (X : C.Ty) : Monoidal.Ty S := Monoidal.Ty.ofList X.inside

  variable {C} {P : Plumbing S}

  /-- Plumbing must admit parallel input and output paths from this region.
  In particular a permutation cannot reorder wires into an ill-typed path. -/
  def componentTyped (region : C.Region) : Monoidal.Layer.Component P → Prop
    | .box b => region = C.boxRegion b
    | .plumbing p =>
      Cat.Composable C.wireGraph region (P.dom p).inside ∧
      Cat.Composable C.wireGraph region (P.cod p).inside ∧
      Cat.codFrom C.wireGraph region (P.dom p).inside =
        Cat.codFrom C.wireGraph region (P.cod p).inside

  /-- Horizontal typing is recursive; region changes thread through the word. -/
  def componentsTyped : C.Region → List (Monoidal.Layer.Component P) → Prop
    | _, [] => True
    | region, c :: cs => componentTyped region c ∧
      componentsTyped (Cat.codFrom C.wireGraph region c.dom.inside) cs

  instance componentTypedDecidable [DecidableEq C.Region] :
      ∀ region (c : Monoidal.Layer.Component P), Decidable (componentTyped (C := C) region c)
    | _, .box _ => inferInstanceAs (Decidable (_ = _))
    | _, .plumbing _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

  instance componentsTypedDecidable [DecidableEq C.Region] :
      ∀ region cs, Decidable (componentsTyped (C := C) (P := P) region cs)
    | _, [] => isTrue trivial
    | region, c :: cs =>
      have := componentsTypedDecidable
        (Cat.codFrom C.wireGraph region c.dom.inside) cs
      inferInstanceAs (Decidable (_ ∧ _))

  /-- The shared normalised layer, with its region typing bundled. -/
  structure Layer (C : Colouring S) (P : Plumbing S) where
    region : C.Region
    raw : Monoidal.Layer P
    typed : componentsTyped region raw.inside

  namespace Layer

    def dom (l : Layer C P) : C.Ty := ⟨l.region, l.raw.dom.inside, sorry⟩
    def cod (l : Layer C P) : C.Ty := ⟨l.region, l.raw.cod.inside, sorry⟩

    theorem parallel (l : Layer C P) :
        l.dom.dom = l.cod.dom ∧ l.dom.cod = l.cod.cod := sorry

    def box (b : S.Box) : Layer C P :=
      ⟨C.boxRegion b, Monoidal.Layer.box b, ⟨rfl, trivial⟩⟩

    abbrev graph (C : Colouring S) (P : Plumbing S) : Cat.Graph :=
      ⟨C.Ty, Layer C P, dom, cod⟩

  end Layer

  /-- The same path implementation, now over coloured layers. -/
  def Diagram (C : Colouring S) (P : Plumbing S) := Cat.Arrow (Layer.graph C P)

  namespace Diagram

    instance category : ABC.Category C.Ty (Diagram C P) :=
      inferInstanceAs (ABC.Category C.Ty (Cat.Arrow (Layer.graph C P)))

    def dom (f : Diagram C P) : C.Ty := Cat.Arrow.dom f
    def cod (f : Diagram C P) : C.Ty := Cat.Arrow.cod f

    def id (X : C.Ty) : Diagram C P := Cat.Arrow.id X
    def box (b : S.Box) : Diagram C P := Cat.Arrow.box (Layer.box b)

    def comp (f g : Diagram C P) (h : f.cod = g.dom := by typecheck) : Diagram C P :=
      Cat.Arrow.comp f g h

    /-- Erasing regions reuses the path map; the result bundles its boundary. -/
    def forget (f : Diagram C P) : CategoryTheory.ArrowBoundary.Hom
        (Monoidal.Diagram.category (P := P)) (Ty.forget C f.dom) (Ty.forget C f.cod) :=
      ⟨Cat.Arrow.map (G := Layer.graph C P) (H := Monoidal.Layer.graph P)
        ⟨Ty.forget C, fun l => ⟨l.raw, sorry⟩⟩ f, sorry⟩

    /-- Restrict the level's explicitly chosen relation to equally typed
    coloured paths. Empty paths at different regions remain distinct. -/
    def model (E : Setoid (Monoidal.Diagram P)) : ABC.Category.Model C.Ty (Diagram C P) where
      toCategory := category
      r f g := f.dom = g.dom ∧ f.cod = g.cod ∧ E.r (forget f).val (forget g).val
      iseqv := sorry
      equiv_boundary := by
        intro f g h
        exact congrArg₂ Prod.mk h.1 h.2.1

    theorem parallel (f : Diagram C P) :
        f.dom.dom = f.cod.dom ∧ f.dom.cod = f.cod.cod := sorry

    /-- Horizontal composition requires a common region, unlike a total tensor
    on arbitrary 1-cells. Both resulting boundaries occur in the hom type. -/
    def horizontal {a b c : C.Region}
        {X Y : CategoryTheory.ArrowBoundary.Hom C.objectCategory a b}
        {U V : CategoryTheory.ArrowBoundary.Hom C.objectCategory b c}
        (f : CategoryTheory.ArrowBoundary.Hom (category (C := C) (P := P)) X.val Y.val)
        (g : CategoryTheory.ArrowBoundary.Hom (category (C := C) (P := P)) U.val V.val) :
        CategoryTheory.ArrowBoundary.Hom (category (C := C) (P := P))
          (C.objectCategory.comp X U).val (C.objectCategory.comp Y V).val := sorry

    /-- Operations for a potential 2-category. Interchange is a separate law:
    the same syntax can also carry a premonoidal relation. -/
    instance twoCategory : CategoryTheory.UnindexedTwoCategory C.Region C.Ty (Diagram C P) where
      objects := C.objectCategory.toUnindexedCategory
      arrows := category.toUnindexedCategory
      parallel := parallel
      horizontal := horizontal

  end Diagram

  /-- Ordinary diagrams are the singleton-region specialisation. -/
  def singleton (S : Signature) : Colouring S where
    Region := Unit
    source _ := ()
    target _ := ()
    boxRegion _ := ()
    domTyped b := Monoidal.Ty.composable (S.dom b)
    codTyped b := Monoidal.Ty.composable (S.cod b)
    parallel := sorry

  /-- Lift the uncoloured word without changing its component data. -/
  def lift (f : Monoidal.Diagram P) : Diagram (singleton S) P :=
    ⟨f.dom, f.inside.map (fun l => ⟨(), l, sorry⟩), sorry⟩

  theorem forget_lift (f : Monoidal.Diagram P) : (Diagram.forget (lift f)).val = f := sorry

end Colouring
end DisCoLean.Monoidal
