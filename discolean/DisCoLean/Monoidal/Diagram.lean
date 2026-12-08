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

namespace Layer

/-- Identity plumbing, i.e. wires, as opposed to a box or a braid. -/
def Component.isWires : Component P → Bool
  | .plumbing p => decide (p = P.id (P.dom p))
  | .box _ => false

/-- The items of these components, the first at offset `n`. -/
def itemsFrom : Nat → List (Component P) → List (Component P × Nat)
  | _, [] => []
  | n, c :: cs => if c.isWires then itemsFrom (n + c.dom.length) cs
    else (c, n) :: itemsFrom (n + c.cod.length) cs

/-- `Layer.boxes_and_offsets`: what is not wires, with its offset, the
length of the type on its left, the items on its left counted by their
codomain. A braid or a permutation is one more item, as in Python. -/
def items (l : Layer P) : List (Component P × Nat) := itemsFrom 0 l.inside

/-- No component for the empty type: a layer has no empty wires. -/
def wiresOf (xs : List S.Ob) : List (Component P) :=
  if xs.isEmpty then [] else [.wires (Ty.ofList xs)]

/-- The word of `Diagram.decode_layer` of one item on the type `X`: wires
either side, merged into the plumbing when the item is plumbing, since a
layer has no adjacent plumbing. -/
def decodeInside (X : Ty S) (c : Component P) (offset : Nat) : List (Component P) :=
  let left := X.inside.take offset
  let right := X.inside.drop (offset + c.dom.length)
  match c with
  | .box _ => wiresOf left ++ c :: wiresOf right
  | .plumbing p =>
    if left.isEmpty && right.isEmpty then [c] else
      [.plumbing (P.category.tensor (P.category.id (Ty.ofList left))
        (P.category.tensor ⟨p, rfl, rfl⟩ (P.category.id (Ty.ofList right)))).val]

/-- `Diagram.decode_layer`: `none` when the word is not a layer. -/
def decode? (X : Ty S) (c : Component P) (offset : Nat) : Option (Layer P) :=
  if h : valid (decodeInside X c offset) = true then some (ofComponents _ h) else none

end Layer

namespace Diagram

variable [DecidableEq S.Ob]

/-- The path of these layers from `X`, if they compose. -/
def ofLayers? (X : Ty S) (layers : List (Layer P)) : Option (Diagram P) :=
  if h : Cat.Composable (Layer.graph P) X layers then some ⟨X, layers, h⟩ else none

/-- `Diagram.decode`, one item per layer: `none` where Python raises. -/
def decode? (X : Ty S) (items : List (Layer.Component P × Nat)) : Option (Diagram P) := do
  ofLayers? X (← go X items)
where
  go (Y : Ty S) : List (Layer.Component P × Nat) → Option (List (Layer P))
    | [] => some []
    | (c, offset) :: rest => do
      let l ← Layer.decode? Y c offset
      pure (l :: (← go l.cod rest))

/-- `Diagram.decode`, its precondition a proof. -/
def decode (X : Ty S) (items : List (Layer.Component P × Nat))
    (h : (decode? X items).isSome = true := by typecheck) : Diagram P :=
  (decode? X items).get h

/-- `Diagram.encode`: the items of each layer. -/
def encode (f : Diagram P) : Ty S × List (List (Layer.Component P × Nat)) :=
  (f.dom, f.inside.map Layer.items)

/-- Every layer has exactly one item. -/
def isStaircase (f : Diagram P) : Bool := f.inside.all (·.items.length == 1)

def toStaircases? (f : Diagram P) : Option (Diagram P) :=
  decode? f.dom (f.inside.flatMap Layer.items)

/-- Flattening the encoding always decodes. -/
theorem toStaircases?_isSome (f : Diagram P) : (toStaircases? f).isSome = true := sorry

/-- `Diagram.to_staircases`: each item in its own layer. -/
def toStaircases (f : Diagram P) : Diagram P :=
  (toStaircases? f).get (toStaircases?_isSome f)

/-- The diagram itself when it is a staircase, as Python leaves it. -/
def staircase (f : Diagram P) : Diagram P := if f.isStaircase then f else f.toStaircases

/-- The new offsets of two items when the lower one goes first, as in
`Diagram.interchange`: `none` when neither is beside the other. -/
def interchangeOffsets (c0 : Layer.Component P) (off0 : Nat)
    (c1 : Layer.Component P) (off1 : Nat) (left : Bool) : Option (Nat × Nat) :=
  let leftOf := decide (off0 + c0.cod.length ≤ off1)
  let rightOf := decide (off1 + c1.dom.length ≤ off0)
  if leftOf && (left || !rightOf) then some (off0, off1 + c0.dom.length - c0.cod.length)
  else if rightOf then some (off0 + c1.cod.length - c1.dom.length, off1)
  else none

/-- Interchange layers `k` and `k + 1` of a staircase. -/
def swapAt? (f : Diagram P) (k : Nat) (left : Bool := false) : Option (Diagram P) :=
  if !f.isStaircase then none else
  match f.inside.drop k with
  | l0 :: l1 :: _ =>
    match l0.items, l1.items with
    | [(c0, off0)], [(c1, off1)] => do
      let (o0, o1) ← interchangeOffsets c0 off0 c1 off1 left
      let mid ← decode? l0.dom [(c1, o1), (c0, o0)]
      ofLayers? f.dom (f.inside.take k ++ mid.inside ++ f.inside.drop (k + 2))
    | _, _ => none
  | _ => none

/-- `Diagram.interchange` from layer `i` to layer `j`, one adjacent step
at a time: `none` where Python raises. -/
def interchange? (f : Diagram P) (i j : Nat) (left : Bool := false) : Option (Diagram P) :=
  if i = j then some f
  else if j < i then (List.range (i - j)).foldlM (fun g k => g.swapAt? (i - k - 1) left) f
  else (List.range (j - i)).foldlM (fun g k => g.swapAt? (i + k) left) f

def canInterchange (f : Diagram P) (i j : Fin f.length) (left : Bool := false) : Bool :=
  (f.interchange? i j left).isSome

/-- `Diagram.interchange`, its precondition a proof. -/
def interchange (f : Diagram P) (i j : Fin f.length) (left : Bool := false)
    (h : f.canInterchange i j left = true := by typecheck) : Diagram P :=
  (f.interchange? i j left).get h

/-- One rewrite step: to the staircases, or one interchange of a
staircase each way, as `InterchangeEquation.swaps` for each layer. -/
def steps (f : Diagram P) : List (Diagram P) :=
  if f.isStaircase then
    (List.range (f.length - 1)).flatMap fun k => [false, true].filterMap (f.swapAt? k ·)
  else [f.toStaircases]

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
