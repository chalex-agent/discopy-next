import DisCoLean.Monoidal.Category
import DisCoLean.Monoidal.Signature

/-!
# Diagram(S), the encoding of a staircase

`Diagram.encode` of a diagram with one box per layer and wires as plumbing:
its domain and its boxes_and_offsets, each box at its offset, the length of the type on
its left, the boxes_and_offsets fitting the domain. `inside` decodes them to layers
`(left, box, right)`, as `Diagram.decode` does. `Monoidal.Encoding` reads the
boxes_and_offsets of any `Monoidal.Diagram` the same way.
-/

namespace DisCoLean.Monoidal.Staircase

variable {S : Signature}

/-- A box with wires on its left and on its right. -/
structure Layer (S : Signature) where
  left : List S.Ob
  box : S.Box
  right : List S.Ob

namespace Layer

  def dom (l : Layer S) : List S.Ob := l.left ++ S.dom l.box ++ l.right
  def cod (l : Layer S) : List S.Ob := l.left ++ S.cod l.box ++ l.right

  def whiskerLeft (Z : List S.Ob) (l : Layer S) : Layer S :=
    { l with left := Z ++ l.left }

  def whiskerRight (l : Layer S) (Z : List S.Ob) : Layer S :=
    { l with right := l.right ++ Z }

  @[simp] theorem dom_whiskerLeft (Z : List S.Ob) (l : Layer S) :
      (whiskerLeft Z l).dom = Z ++ l.dom := by simp [whiskerLeft, dom]

  @[simp] theorem cod_whiskerLeft (Z : List S.Ob) (l : Layer S) :
      (whiskerLeft Z l).cod = Z ++ l.cod := by simp [whiskerLeft, cod]

  @[simp] theorem dom_whiskerRight (l : Layer S) (Z : List S.Ob) :
      (whiskerRight l Z).dom = l.dom ++ Z := by simp [whiskerRight, dom]

  @[simp] theorem cod_whiskerRight (l : Layer S) (Z : List S.Ob) :
      (whiskerRight l Z).cod = l.cod ++ Z := by simp [whiskerRight, cod]

end Layer

/-- The layers compose, starting from `X`. -/
def Composable : List S.Ob → List (Layer S) → Prop
  | _, [] => True
  | X, l :: ls => l.dom = X ∧ Composable l.cod ls

/-- Where the layers end, starting from `X`. -/
def codFrom : List S.Ob → List (Layer S) → List S.Ob
  | X, [] => X
  | _, l :: ls => codFrom l.cod ls

theorem codFrom_append (X : List S.Ob) (ls ms : List (Layer S)) :
    codFrom X (ls ++ ms) = codFrom (codFrom X ls) ms := by
  induction ls generalizing X with
  | nil => rfl
  | cons l ls ih => exact ih l.cod

theorem composable_append {X : List S.Ob} {ls ms : List (Layer S)} :
    Composable X (ls ++ ms) ↔ Composable X ls ∧ Composable (codFrom X ls) ms := by
  induction ls generalizing X with
  | nil => simp [Composable, codFrom]
  | cons l ls ih => simp [Composable, codFrom, ih, and_assoc]

theorem composable_whiskerLeft (Z : List S.Ob) {X : List S.Ob}
    {ls : List (Layer S)} (h : Composable X ls) :
    Composable (Z ++ X) (ls.map (Layer.whiskerLeft Z)) := by
  induction ls generalizing X with
  | nil => trivial
  | cons l ls ih => exact ⟨by simp [h.1], by simpa using ih h.2⟩

theorem composable_whiskerRight (Z : List S.Ob) {X : List S.Ob}
    {ls : List (Layer S)} (h : Composable X ls) :
    Composable (X ++ Z) (ls.map (Layer.whiskerRight · Z)) := by
  induction ls generalizing X with
  | nil => trivial
  | cons l ls ih => exact ⟨by simp [h.1], by simpa using ih h.2⟩

theorem codFrom_whiskerLeft (Z X : List S.Ob) (ls : List (Layer S)) :
    codFrom (Z ++ X) (ls.map (Layer.whiskerLeft Z)) = Z ++ codFrom X ls := by
  induction ls generalizing X with
  | nil => rfl
  | cons l ls ih => simpa [codFrom] using ih l.cod

theorem codFrom_whiskerRight (Z X : List S.Ob) (ls : List (Layer S)) :
    codFrom (X ++ Z) (ls.map (Layer.whiskerRight · Z)) = codFrom X ls ++ Z := by
  induction ls generalizing X with
  | nil => rfl
  | cons l ls ih => simpa [codFrom] using ih l.cod

/-- The layer of the box `b` at offset `o` on the wires `X`. -/
def Layer.at (X : List S.Ob) (b : S.Box) (o : Nat) : Layer S :=
  ⟨X.take o, b, X.drop (o + (S.dom b).length)⟩

/-- The item of a layer: its box at its offset. -/
def Layer.item (l : Layer S) : S.Box × Nat := (l.box, l.left.length)

/-- `Diagram.decode`: a layer for each box at its offset, from the wires `X`. -/
def decode : List S.Ob → List (S.Box × Nat) → List (Layer S)
  | _, [] => []
  | X, (b, o) :: rest => Layer.at X b o :: decode (Layer.at X b o).cod rest

/-- Items that fit the wires `X`: each box sits on wires of its domain, where
Python's `Diagram.decode` would raise. -/
def Fits : List S.Ob → List (S.Box × Nat) → Prop
  | _, [] => True
  | X, (b, o) :: rest => o + (S.dom b).length ≤ X.length ∧
      (Layer.at X b o).dom = X ∧ Fits (Layer.at X b o).cod rest

instance decidableFits [DecidableEq S.Ob] : (X : List S.Ob) → (I : List (S.Box × Nat)) →
    Decidable (Fits X I)
  | _, [] => isTrue trivial
  | X, (b, o) :: rest => @instDecidableAnd _ _ _
      (@instDecidableAnd _ _ _ (decidableFits (Layer.at X b o).cod rest))

theorem composable_decode : ∀ {X : List S.Ob} {I : List (S.Box × Nat)},
    Fits X I → Composable X (decode X I)
  | _, [], _ => trivial
  | _, (_, _) :: _, ⟨_, h, hr⟩ => ⟨h, composable_decode hr⟩

theorem Layer.at_item {X : List S.Ob} {l : Layer S} (h : l.dom = X) :
    Layer.at X l.box l.left.length = l := by
  subst h; cases l; simp [Layer.at, Layer.dom]

/-- The boxes_and_offsets of composable layers fit and decode back to them. -/
theorem decode_items : ∀ {X : List S.Ob} {ls : List (Layer S)}, Composable X ls →
    decode X (ls.map Layer.item) = ls ∧ Fits X (ls.map Layer.item)
  | _, [], _ => ⟨rfl, trivial⟩
  | X, l :: ls, ⟨h, hc⟩ => by
    have hl := Layer.at_item h
    obtain ⟨ih, ihf⟩ := decode_items hc
    simp only [List.map_cons, Layer.item, decode, Fits] at ih ihf ⊢
    rw [hl]
    exact ⟨by rw [ih], by subst h; simp [Layer.dom], h, ihf⟩

/-- Items that fit are those of their layers. -/
theorem items_decode : ∀ {X : List S.Ob} {I : List (S.Box × Nat)}, Fits X I →
    (decode X I).map Layer.item = I
  | _, [], _ => rfl
  | X, (b, o) :: r, ⟨hle, _, hr⟩ => by
    show (Layer.at X b o).item :: (decode (Layer.at X b o).cod r).map Layer.item = (b, o) :: r
    rw [items_decode hr]
    simp [Layer.item, Layer.at]; omega

/-- A diagram: a domain and the boxes_and_offsets of its layers, which fit it. -/
structure Diagram (S : Signature) where
  dom : List S.Ob
  boxes_and_offsets : List (S.Box × Nat)
  fits : Fits dom boxes_and_offsets

namespace Diagram

  /-- The layers of a diagram, decoded from its boxes_and_offsets. -/
  def inside (f : Diagram S) : List (Layer S) := decode f.dom f.boxes_and_offsets

  theorem composable (f : Diagram S) : Composable f.dom f.inside := composable_decode f.fits

  /-- The diagram of composable layers. -/
  def ofLayers (X : List S.Ob) (ls : List (Layer S)) (h : Composable X ls) : Diagram S :=
    ⟨X, ls.map Layer.item, (decode_items h).2⟩

  @[simp] theorem dom_ofLayers {X : List S.Ob} {ls : List (Layer S)} (h : Composable X ls) :
      (ofLayers X ls h).dom = X := rfl

  @[simp] theorem inside_ofLayers {X : List S.Ob} {ls : List (Layer S)} (h : Composable X ls) :
      (ofLayers X ls h).inside = ls := (decode_items h).1

  theorem items_eq (f : Diagram S) : f.boxes_and_offsets = f.inside.map Layer.item :=
    (items_decode f.fits).symm

  @[ext] theorem ext {f g : Diagram S} (dom : f.dom = g.dom)
      (inside : f.inside = g.inside) : f = g := by
    have boxes_and_offsets : f.boxes_and_offsets = g.boxes_and_offsets := by rw [items_eq f, items_eq g, inside]
    cases f; cases g; cases dom; cases boxes_and_offsets; rfl

  /-- A diagram is its domain and its boxes_and_offsets. -/
  theorem ext_items {f g : Diagram S} (dom : f.dom = g.dom) (boxes_and_offsets : f.boxes_and_offsets = g.boxes_and_offsets) :
      f = g := by
    cases f; cases g; cases dom; cases boxes_and_offsets; rfl

  theorem ofLayers_self (f : Diagram S) : ofLayers f.dom f.inside f.composable = f :=
    ext rfl (inside_ofLayers _)

  def cod (f : Diagram S) : List S.Ob := codFrom f.dom f.inside

  /-- The identity is the empty list of layers. -/
  def id (X : List S.Ob) : Diagram S := ⟨X, [], trivial⟩

  @[simp] theorem inside_id (X : List S.Ob) : (id X).inside = [] := rfl

  theorem ofLayers_nil {X : List S.Ob} (h : Composable X []) : ofLayers X [] h = id X := rfl

  /-- Composition is concatenation; a diagram that does not compose with the
  next is left as it is, where the Python raises. -/
  def comp [DecidableEq S.Ob] (f g : Diagram S) : Diagram S :=
    if h : f.cod = g.dom then
      ofLayers f.dom (f.inside ++ g.inside)
        (composable_append.2 ⟨f.composable, by rw [← cod, h]; exact g.composable⟩)
    else f

  /-- `Z ⋊ f` adds `Z` to the left of every layer. -/
  def whiskerLeft (Z : List S.Ob) (f : Diagram S) : Diagram S :=
    ofLayers (Z ++ f.dom) (f.inside.map (Layer.whiskerLeft Z))
      (composable_whiskerLeft Z f.composable)

  /-- `f ⋉ Z` adds `Z` to the right of every layer. -/
  def whiskerRight (f : Diagram S) (Z : List S.Ob) : Diagram S :=
    ofLayers (f.dom ++ Z) (f.inside.map (Layer.whiskerRight · Z))
      (composable_whiskerRight Z f.composable)

  /-- A box as a diagram of one layer. -/
  def box (b : S.Box) : Diagram S :=
    ofLayers (S.dom b) [⟨[], b, []⟩] (by simp [Composable, Layer.dom])

  @[simp] theorem dom_box (b : S.Box) : (box b).dom = S.dom b := rfl

  @[simp] theorem inside_box (b : S.Box) : (box b).inside = [⟨[], b, []⟩] := inside_ofLayers _

  @[simp] theorem cod_box (b : S.Box) : (box b).cod = S.cod b := by
    rw [cod, inside_box]; simp [codFrom, Layer.cod]

  @[simp] theorem dom_whiskerLeft (Z : List S.Ob) (f : Diagram S) :
      (whiskerLeft Z f).dom = Z ++ f.dom := rfl

  @[simp] theorem inside_whiskerLeft (Z : List S.Ob) (f : Diagram S) :
      (whiskerLeft Z f).inside = f.inside.map (Layer.whiskerLeft Z) := inside_ofLayers _

  @[simp] theorem dom_whiskerRight (f : Diagram S) (Z : List S.Ob) :
      (whiskerRight f Z).dom = f.dom ++ Z := rfl

  @[simp] theorem inside_whiskerRight (f : Diagram S) (Z : List S.Ob) :
      (whiskerRight f Z).inside = f.inside.map (Layer.whiskerRight · Z) := inside_ofLayers _

  theorem cod_whiskerLeft (Z : List S.Ob) (f : Diagram S) :
      (whiskerLeft Z f).cod = Z ++ f.cod := by
    rw [cod, inside_whiskerLeft]; exact codFrom_whiskerLeft Z f.dom f.inside

  theorem cod_whiskerRight (f : Diagram S) (Z : List S.Ob) :
      (whiskerRight f Z).cod = f.cod ++ Z := by
    rw [cod, inside_whiskerRight]; exact codFrom_whiskerRight Z f.dom f.inside

  variable [DecidableEq S.Ob]

  theorem dom_comp {f g : Diagram S} (h : f.cod = g.dom) :
      (comp f g).dom = f.dom := by simp [comp, h]

  theorem inside_comp {f g : Diagram S} (h : f.cod = g.dom) :
      (comp f g).inside = f.inside ++ g.inside := by simp [comp, h]

  theorem cod_comp {f g : Diagram S} (h : f.cod = g.dom) :
      (comp f g).cod = g.cod := by
    simp only [cod, dom_comp h, inside_comp h, codFrom_append]
    exact congrArg (codFrom · g.inside) h

  theorem whiskerLeft_comp (Z : List S.Ob) {f g : Diagram S} (h : f.cod = g.dom) :
      whiskerLeft Z (comp f g) = comp (whiskerLeft Z f) (whiskerLeft Z g) := by
    have h' : (whiskerLeft Z f).cod = (whiskerLeft Z g).dom := by
      rw [cod_whiskerLeft, h]; rfl
    apply ext
    · rw [dom_comp h']; simp [whiskerLeft, dom_comp h]
    · rw [inside_comp h']; simp [whiskerLeft, inside_comp h]

  theorem comp_whiskerRight {f g : Diagram S} (Z : List S.Ob) (h : f.cod = g.dom) :
      whiskerRight (comp f g) Z = comp (whiskerRight f Z) (whiskerRight g Z) := by
    have h' : (whiskerRight f Z).cod = (whiskerRight g Z).dom := by
      rw [cod_whiskerRight, h]; rfl
    apply ext
    · rw [dom_comp h']; simp [whiskerRight, dom_comp h]
    · rw [inside_comp h']; simp [whiskerRight, inside_comp h]

  /-- Diagram(S) is a strict premonoidal category: objects are lists of
  generating objects under concatenation. -/
  def premonoidal (S : Signature) [DecidableEq S.Ob] : StrictPremonoidal where
    Ob := List S.Ob
    Hom := Diagram S
    dom := dom
    cod := cod
    id := id
    comp := comp
    dom_id _ := rfl
    cod_id _ := rfl
    dom_comp _ _ := dom_comp
    cod_comp _ _ := cod_comp
    id_comp f := by
      have h : (id f.dom).cod = f.dom := rfl
      apply ext
      · rw [dom_comp h]; rfl
      · rw [inside_comp h]; rfl
    comp_id f := by
      have h : f.cod = (id f.cod).dom := rfl
      apply ext
      · rw [dom_comp h]
      · rw [inside_comp h, inside_id, List.append_nil]
    assoc f g k fg gk := by
      have fg' : f.cod = (comp g k).dom := by rw [dom_comp gk]; exact fg
      have gk' : (comp f g).cod = k.dom := by rw [cod_comp fg]; exact gk
      apply ext
      · rw [dom_comp gk', dom_comp fg, dom_comp fg']
      · rw [inside_comp gk', inside_comp fg, inside_comp fg', inside_comp gk,
          List.append_assoc]
    unit := []
    tensor := (· ++ ·)
    unit_tensor := List.nil_append
    tensor_unit := List.append_nil
    tensor_assoc := List.append_assoc
    whiskerLeft := whiskerLeft
    whiskerRight := whiskerRight
    dom_whiskerLeft _ _ := rfl
    cod_whiskerLeft := cod_whiskerLeft
    dom_whiskerRight _ _ := rfl
    cod_whiskerRight := cod_whiskerRight
    whiskerLeft_id _ _ := rfl
    id_whiskerRight _ _ := rfl
    whiskerLeft_comp Z _ _ := whiskerLeft_comp Z
    comp_whiskerRight _ _ Z := comp_whiskerRight Z
    unit_whiskerLeft f := by
      apply ext
      · rfl
      · rw [inside_whiskerLeft]; exact List.map_id'' (fun _ => rfl) _
    whiskerRight_unit f := by
      apply ext
      · exact List.append_nil _
      · rw [inside_whiskerRight]
        exact List.map_id'' (fun l => by cases l; simp [Layer.whiskerRight]) _
    tensor_whiskerLeft X Y f := by
      apply ext <;> simp [List.map_map, Function.comp_def, Layer.whiskerLeft]
    whiskerRight_tensor f X Y := by
      apply ext <;> simp [List.map_map, Function.comp_def, Layer.whiskerRight]
    whisker_assoc X f Y := by
      apply ext <;> simp [List.map_map, Function.comp_def, Layer.whiskerLeft,
        Layer.whiskerRight]

  /-- The tensor of two diagrams, the first one first. -/
  def tensor (f g : Diagram S) : Diagram S := (premonoidal S).tensorHom f g

  /-- Interchange holds for two boxes only when they are one scalar. -/
  theorem interchange_iff (f g : S.Box) :
      comp (whiskerRight (box f) (S.dom g)) (whiskerLeft (S.cod f) (box g))
        = comp (whiskerLeft (S.dom f) (box g)) (whiskerRight (box f) (S.cod g))
      ↔ f = g ∧ S.dom f = [] ∧ S.cod f = [] := by
    have left : (whiskerRight (box f) (S.dom g)).cod
        = (whiskerLeft (S.cod f) (box g)).dom := by
      simp [cod, codFrom, Layer.cod, Layer.whiskerRight]
    have right : (whiskerLeft (S.dom f) (box g)).cod
        = (whiskerRight (box f) (S.cod g)).dom := by
      simp [cod, codFrom, Layer.cod, Layer.whiskerLeft]
    constructor
    · intro h
      have layers := congrArg Diagram.inside h
      rw [inside_comp left, inside_comp right] at layers
      simp [Layer.whiskerRight,
        Layer.whiskerLeft] at layers
      obtain ⟨⟨hdom, hfg, _⟩, hcod, _, _⟩ := layers
      exact ⟨hfg, hdom, hcod⟩
    · rintro ⟨rfl, hdom, hcod⟩
      apply ext
      · rw [dom_comp left, dom_comp right]; simp [hdom]
      · rw [inside_comp left, inside_comp right]
        simp [Layer.whiskerRight,
          Layer.whiskerLeft, hdom, hcod]

end Diagram

end DisCoLean.Monoidal.Staircase
