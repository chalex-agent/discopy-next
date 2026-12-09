import DisCoLean.ABC
import DisCoLean.Utils

/-!
# `cat.Arrow`, the arrows of the free category on a graph

An arrow is a domain and the boxes `inside` it, with the proof that they
compose, its typing judgement: the type is not indexed by its domain and
codomain, so that rewriting an arrow never transports along an equality of
objects. Every free category of DisCoPy is a `Cat.Arrow` of some graph:
`monoidal.Ty` of wires, `monoidal.Diagram` of layers.

A level reuses another as the Python subclasses it: its type is a `def` of
the other, so that it gets the `Setoid` it chooses and no other, and it takes
the operations it shares with `inferInstanceAs`.
-/

namespace DisCoLean.Cat

/-- A graph: generating objects, boxes, and the domain and codomain of each
box. -/
structure Graph where
  Ob : Type
  Box : Type
  dom : Box → Ob
  cod : Box → Ob

variable {G : Graph}

/-- The boxes compose, starting from `X`: the typing judgement of arrows,
from the rules `ax` and `cut` of `abc.Category`. -/
def Composable (G : Graph) : G.Ob → List G.Box → Prop
  | _, [] => True
  | X, b :: bs => G.dom b = X ∧ Composable G (G.cod b) bs

instance decidableComposable [DecidableEq G.Ob] :
    ∀ X bs, Decidable (Composable G X bs)
  | _, [] => isTrue trivial
  | _, b :: bs =>
    have := decidableComposable (G.cod b) bs
    inferInstanceAs (Decidable (_ ∧ _))

/-- Where the boxes end, starting from `X`. -/
def codFrom (G : Graph) : G.Ob → List G.Box → G.Ob
  | X, [] => X
  | _, b :: bs => codFrom G (G.cod b) bs

theorem codFrom_append (X : G.Ob) (bs cs : List G.Box) :
    codFrom G X (bs ++ cs) = codFrom G (codFrom G X bs) cs := by
  induction bs generalizing X with
  | nil => rfl
  | cons b bs ih => exact ih _

/-- `cat.Arrow`: a domain and the boxes inside, which compose. -/
structure Arrow (G : Graph) where
  dom : G.Ob
  inside : List G.Box
  composable : Composable G dom inside

namespace Arrow

  @[ext] theorem ext {f g : Arrow G} (dom : f.dom = g.dom)
      (inside : f.inside = g.inside) : f = g := by
    cases f; cases g; cases dom; cases inside; rfl

  instance [DecidableEq G.Ob] [DecidableEq G.Box] : DecidableEq (Arrow G) :=
    fun f g => if h : f.dom = g.dom ∧ f.inside = g.inside
      then isTrue (ext h.1 h.2) else isFalse (by rintro rfl; exact h ⟨rfl, rfl⟩)

  def cod (f : Arrow G) : G.Ob := codFrom G f.dom f.inside

  /-- The identity, with nothing inside. -/
  def id (X : G.Ob) : Arrow G := ⟨X, [], trivial⟩

  /-- A box as an arrow. -/
  def box (b : G.Box) : Arrow G := ⟨G.dom b, [b], ⟨rfl, trivial⟩⟩

  theorem composable_append {X : G.Ob} {bs cs : List G.Box} :
      Composable G X (bs ++ cs) ↔ Composable G X bs ∧ Composable G (codFrom G X bs) cs := by
    induction bs generalizing X with
    | nil => simp [Composable, codFrom]
    | cons b bs ih => simp [Composable, codFrom, ih, and_assoc]

  /-- `Arrow.then`: concatenation, of arrows that compose, where the Python
  raises `AxiomError`. -/
  def comp (f g : Arrow G) (h : f.cod = g.dom := by typecheck) : Arrow G :=
    ⟨f.dom, f.inside ++ g.inside, composable_append.2 ⟨f.composable,
      (show codFrom G f.dom f.inside = g.dom from h) ▸ g.composable⟩⟩

  @[simp] theorem comp_dom (f g : Arrow G) (h : f.cod = g.dom) : (comp f g h).dom = f.dom := rfl
  @[simp] theorem comp_inside (f g : Arrow G) (h : f.cod = g.dom) :
      (comp f g h).inside = f.inside ++ g.inside := rfl

  theorem cod_comp (f g : Arrow G) (h : f.cod = g.dom) : (comp f g h).cod = g.cod := by
    change codFrom G f.dom (f.inside ++ g.inside) = codFrom G g.dom g.inside
    rw [codFrom_append]; exact congrArg (codFrom G · g.inside) h

  /-- A map of graphs, on objects and on boxes. -/
  structure _root_.DisCoLean.Cat.Graph.Hom (G H : Graph) where
    ob : G.Ob → H.Ob
    box : (b : G.Box) → CategoryTheory.ArrowBoundary.Hom
      (⟨H.dom, H.cod⟩ : CategoryTheory.ArrowBoundary H.Ob H.Box)
      (ob (G.dom b)) (ob (G.cod b))

  /-- An arrow sent box by box along a map of graphs. -/
  def map {H : Graph} (F : G.Hom H) (f : Arrow G) : Arrow H :=
    ⟨F.ob f.dom, f.inside.map (fun b => (F.box b).val), sorry⟩

  /-- The free category is an `abc.Category`. Its operations bundle boundary
  proofs with raw arrows, without changing their representation. -/
  instance category : ABC.Category G.Ob (Arrow G) where
    dom := dom
    cod := cod
    id X := ⟨id X, rfl, rfl⟩
    comp f g := ⟨comp f.val g.val (f.property.2.trans g.property.1.symm),
      f.property.1, (cod_comp _ _ _).trans g.property.2⟩

  instance setoid : Setoid (Arrow G) := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩

  /-- The laws hold on the nose: identities are empty, composition is
  concatenation. -/
  theorem laws : (category (G := G)).Laws where
    unitality A B f := by
      obtain ⟨f, rfl, rfl⟩ := f
      exact ⟨ext rfl (List.nil_append _), ext rfl (List.append_nil _).symm⟩
    associativity A B C D f g h := ext rfl (List.append_assoc _ _ _)
    comp_congruence A B C f f' g g' hf hg := by
      obtain rfl : f = f' := Subtype.ext hf
      obtain rfl : g = g' := Subtype.ext hg
      exact Setoid.refl _

end Arrow

/-- `cat.Functor`: the images of generating objects and arrows, in a free
or semantic category. The source signature determines the generators;
`ar` specifies their boundary-checked interpretation directly. -/
structure Functor (G : Graph) (Ob Ar : Type) [C : ABC.Category Ob Ar] where
  ob : G.Ob → Ob
  ar : (b : G.Box) → CategoryTheory.ArrowBoundary.Hom C.toArrowBoundary
    (ob (G.dom b)) (ob (G.cod b))

namespace Functor

  variable {Ob Ar : Type} [C : ABC.Category Ob Ar]

  /-- `Functor.__call__`: start at the identity and compose the image of
  each generator in order. The same fold evaluates paths of wires or layers;
  it needs no decidable equality or normal form in the codomain. -/
  def map (F : Functor G Ob Ar) (f : Arrow G) :
      CategoryTheory.ArrowBoundary.Hom C.toArrowBoundary
        (F.ob f.dom) (F.ob f.cod) :=
    go f.dom f.inside f.composable (C.id (F.ob f.dom))
  where
    go (X : G.Ob) (bs : List G.Box) (h : Composable G X bs)
        {A : Ob} (acc : CategoryTheory.ArrowBoundary.Hom C.toArrowBoundary A (F.ob X)) :
        CategoryTheory.ArrowBoundary.Hom C.toArrowBoundary A (F.ob (codFrom G X bs)) :=
      match bs with
      | [] => acc
      | b :: bs => go (G.cod b) bs h.2
          (C.comp acc ((F.ar b).cast (congrArg F.ob h.1) rfl))

  theorem map_id (F : Functor G Ob Ar) (X : G.Ob) :
      (F.map (Arrow.id X)).val = (C.id (F.ob X)).val := rfl

  /-- Composition is preserved up to the codomain's chosen equivalence,
  not necessarily as literal equality of semantic programs. -/
  theorem map_comp [Setoid Ar] [C.Laws] (F : Functor G Ob Ar)
      (f g : Arrow G) (h : f.cod = g.dom) :
      (F.map (f.comp g h)).val ≈
        (C.comp (F.map f) ((F.map g).cast (congrArg F.ob h.symm) rfl)).val := sorry

end Functor

end DisCoLean.Cat
