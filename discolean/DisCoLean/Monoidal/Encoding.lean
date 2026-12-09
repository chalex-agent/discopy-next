import DisCoLean.Monoidal.Diagram
import DisCoLean.Monoidal.Staircase.Diagram

/-!
# The encoding of a diagram

`Diagram.encode` and `Diagram.decode`: a diagram is its domain and, for each
layer, its boxes_and_offsets, i.e. the boxes and the plumbing that is not wires, each
with its offset, the length of the type on its left. Flattened, the boxes_and_offsets of
a diagram `Fits` its domain and decode to its staircases, one item a layer
(`to_staircases?_isSome`): `Monoidal.Staircase` is this encoding when the
plumbing is wires, the only data its coherence theorem needs.
-/

namespace DisCoLean.Monoidal
variable {S : Signature} {P : Plumbing S}

namespace Layer

  /-- Identity plumbing, i.e. wires, as opposed to a box or a braid. -/
  def Component.isWires : Component P → Bool
    | .plumbing p => decide (p = P.id (P.dom p))
    | .box _ => false

  /-- The boxes_and_offsets of these components, the first at offset `n`. -/
  def itemsFrom : Nat → List (Component P) → List (Component P × Nat)
    | _, [] => []
    | n, c :: cs => if c.isWires then itemsFrom (n + c.dom.length) cs
      else (c, n) :: itemsFrom (n + c.cod.length) cs

  /-- `Layer.boxes_and_offsets`: what is not wires, with its offset, the
  length of the type on its left, the boxes_and_offsets on its left counted by their
  codomain. A braid or a permutation is one more item, as in Python. -/
  def boxes_and_offsets (l : Layer P) : List (Component P × Nat) := itemsFrom 0 l.inside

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
  def decode_layer? (X : Ty S) (c : Component P) (offset : Nat) : Option (Layer P) :=
    if h : valid (decodeInside X c offset) = true then some (ofComponents _ h) else none

end Layer

namespace Diagram

  variable [DecidableEq S.Ob]

  /-- The path of these layers from `X`, if they compose. -/
  def ofLayers? (X : Ty S) (layers : List (Layer P)) : Option (Diagram P) :=
    if h : Cat.Composable (Layer.graph P) X layers then some ⟨X, layers, h⟩ else none

  /-- `Diagram.decode`, one item per layer: `none` where Python raises. -/
  def decode? (X : Ty S) (boxes_and_offsets : List (Layer.Component P × Nat)) : Option (Diagram P) := do
    ofLayers? X (← go X boxes_and_offsets)
  where
    go (Y : Ty S) : List (Layer.Component P × Nat) → Option (List (Layer P))
      | [] => some []
      | (c, offset) :: rest => do
        let l ← Layer.decode_layer? Y c offset
        pure (l :: (← go l.cod rest))

  /-- `Diagram.decode`, its precondition a proof. -/
  def decode (X : Ty S) (boxes_and_offsets : List (Layer.Component P × Nat))
      (h : (decode? X boxes_and_offsets).isSome = true := by typecheck) : Diagram P :=
    (decode? X boxes_and_offsets).get h

  /-- `Diagram.encode`: the boxes_and_offsets of each layer. -/
  def encode (f : Diagram P) : Ty S × List (List (Layer.Component P × Nat)) :=
    (f.dom, f.inside.map Layer.boxes_and_offsets)

  /-- Every layer has exactly one item. -/
  def isStaircase (f : Diagram P) : Bool := f.inside.all (·.boxes_and_offsets.length == 1)

  def to_staircases? (f : Diagram P) : Option (Diagram P) :=
    decode? f.dom (f.inside.flatMap Layer.boxes_and_offsets)

  /-- `Diagram.to_staircases`: each item in its own layer. The decoding never
  fails (`to_staircases?_isSome`, proved with the offset lemmas of
  `Monoidal.Congruence`), so the default is never taken. -/
  def to_staircases (f : Diagram P) : Diagram P := (to_staircases? f).getD f

  /-- The diagram itself when it is a staircase, as Python leaves it. -/
  def staircase (f : Diagram P) : Diagram P := if f.isStaircase then f else f.to_staircases

end Diagram

namespace Diagram

  /-- An item of a staircase: its box or plumbing, at its offset. -/
  abbrev Item (P : Plumbing S) := Layer.Component P × Nat

end Diagram

namespace Layer

  theorem Component.dom_eq_cod {c : Component P} (h : c.isWires = true) : c.dom = c.cod := by
    cases c with
    | box => simp [Component.isWires] at h
    | plumbing p =>
      simp only [Component.isWires, decide_eq_true_eq] at h
      simp only [Component.dom, Component.cod]
      rw [h, Plumbing.dom_id, Plumbing.cod_id]

  theorem domOf_eq_codOf {cs : List (Component P)} (h : ∀ c ∈ cs, c.isWires = true) :
      domOf cs = codOf cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [domOf_cons, codOf_cons, Component.dom_eq_cod (h c (by simp)),
        ih (fun d hd => h d (by simp [hd]))]

  theorem itemsFrom_eq_nil {n : Nat} {cs : List (Component P)} :
      itemsFrom n cs = [] ↔ ∀ c ∈ cs, c.isWires = true := by
    induction cs generalizing n with
    | nil => simp [itemsFrom]
    | cons c cs ih => by_cases h : c.isWires = true <;> simp [itemsFrom, h, ih]

  theorem length_itemsFrom (n : Nat) (cs : List (Component P)) :
      (itemsFrom n cs).length = (cs.filter (!·.isWires)).length := by
    induction cs generalizing n with
    | nil => rfl
    | cons c cs ih => by_cases h : c.isWires = true <;> simp [itemsFrom, h, ih]

  /-- A word with one item is that item between wires. -/
  theorem itemsFrom_eq_singleton {n m : Nat} {c : Component P} {cs : List (Component P)}
      (h : itemsFrom n cs = [(c, m)]) : ∃ pre post, cs = pre ++ c :: post ∧
        c.isWires = false ∧ (∀ d ∈ pre, d.isWires = true) ∧ (∀ d ∈ post, d.isWires = true) ∧
        n + (domOf pre).length = m := by
    induction cs generalizing n with
    | nil => simp [itemsFrom] at h
    | cons d ds ih =>
      by_cases hd : d.isWires = true
      · simp only [itemsFrom, hd, ite_true] at h
        obtain ⟨pre, post, rfl, hc, hpre, hpost, hn⟩ := ih h
        refine ⟨d :: pre, post, rfl, hc, ?_, hpost, ?_⟩
        · simpa [hd] using hpre
        · simp only [Ty.length] at hn; simp; omega
      · simp only [itemsFrom, hd, Bool.false_eq_true, ite_false, List.cons.injEq,
          Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        exact ⟨[], ds, rfl, by simpa using hd, by simp, itemsFrom_eq_nil.1 h, by simp⟩

  /-- One item at `m`: the domain and codomain are the item's between the
  same wires, `m` letters on the left. -/
  theorem boundary_of_items {l : Layer P} {c : Component P} {m : Nat}
      (h : l.boxes_and_offsets = [(c, m)]) : ∃ A B, l.dom.inside = A ++ c.dom.inside ++ B ∧
        l.cod.inside = A ++ c.cod.inside ++ B ∧ A.length = m := by
    obtain ⟨pre, post, hl, -, hpre, hpost, hm⟩ := itemsFrom_eq_singleton h
    refine ⟨domOf pre, domOf post, ?_, ?_, by omega⟩
    · simp [dom_inside, hl]
    · simp [cod_inside, hl, domOf_eq_codOf hpre, domOf_eq_codOf hpost]

end Layer

/-- The word `X` with the `d` letters at `off` replaced by `C`. -/
def replaceAt {α : Type} (X : List α) (off d : Nat) (C : List α) : List α :=
  X.take off ++ C ++ X.drop (off + d)

theorem replaceAt_eq {α : Type} {A D B C : List α} {off d : Nat}
    (hoff : off = A.length) (hd : d = D.length) :
    replaceAt (A ++ D ++ B) off d C = A ++ C ++ B := by
  subst hoff hd
  simp [replaceAt, List.take_left', List.append_assoc, List.drop_append]

/-- The words around two letters `D1` left of `D0`, with `M` between them. -/
theorem take_swap {α : Type} (A D1 M X : List α) :
    (A ++ (D1 ++ M) ++ X).take (A.length + (D1.length + M.length)) = A ++ (D1 ++ M) :=
  List.take_left' (by simp)

theorem drop_swap {α : Type} (A D1 M D0 R : List α) :
    (A ++ (D1 ++ M) ++ (D0 ++ R)).drop (A.length + (D1.length + M.length) + D0.length) = R := by
  rw [← List.append_assoc]; exact List.drop_left' (by simp; omega)

theorem replaceAt_swap_right {α : Type} (A D1 M D0 R C0 : List α) :
    replaceAt (A ++ (D1 ++ M) ++ (D0 ++ R)) (A.length + (D1.length + M.length)) D0.length C0
      = A ++ (D1 ++ M) ++ (C0 ++ R) := by
  have := replaceAt_eq (A := A ++ (D1 ++ M)) (D := D0) (B := R) (C := C0)
    (off := A.length + (D1.length + M.length)) (by simp) rfl
  simpa [List.append_assoc] using this

theorem take_swap_left {α : Type} (A Y X : List α) : (A ++ Y ++ X).take A.length = A := by
  rw [List.append_assoc]; exact List.take_left' rfl

theorem drop_swap_left {α : Type} (A D1 M X : List α) :
    (A ++ (D1 ++ M) ++ X).drop (A.length + D1.length) = M ++ X := by
  rw [List.append_assoc, List.append_assoc, ← List.append_assoc A D1]
  exact List.drop_left' (by simp)

theorem replaceAt_swap_left {α : Type} (A D1 M X C1 : List α) :
    replaceAt (A ++ (D1 ++ M) ++ X) A.length D1.length C1 = A ++ (C1 ++ M) ++ X := by
  have := replaceAt_eq (A := A) (D := D1) (B := M ++ X) (C := C1) (off := A.length) rfl rfl
  simpa [List.append_assoc] using this

namespace Layer

  theorem domOf_wiresOf (xs : List S.Ob) : domOf (wiresOf (P := P) xs) = xs := by
    unfold wiresOf; split <;> simp_all [Component.wires, Component.dom]

  theorem codOf_wiresOf (xs : List S.Ob) : codOf (wiresOf (P := P) xs) = xs := by
    unfold wiresOf; split <;> simp_all [Component.wires, Component.cod]

  theorem wiresOf_isWires (xs : List S.Ob) : ∀ c ∈ wiresOf (P := P) xs, c.isWires = true := by
    unfold wiresOf; split <;> simp [Component.wires, Component.isWires]

  @[simp] theorem ofComponents_inside (cs : List (Component P)) (h : valid cs = true) :
      (ofComponents cs h).inside = cs := rfl

  /-- A decoded layer: its item between the wires of `X`. -/
  theorem decode_layer?_boundary {X : Ty S} {c : Component P} {off : Nat} {l : Layer P}
      (h : decode_layer? X c off = some l) :
      l.dom.inside = replaceAt X.inside off c.dom.length c.dom.inside ∧
      l.cod.inside = replaceAt X.inside off c.dom.length c.cod.inside ∧
      (l.boxes_and_offsets.length = 1) := by
    unfold decode_layer? at h
    split at h
    · rename_i hv
      cases h
      simp only [dom_inside, cod_inside, boxes_and_offsets, ofComponents_inside]
      cases c with
      | box b =>
        simp only [decodeInside, domOf_append, domOf_cons, codOf_append, codOf_cons,
          domOf_wiresOf, codOf_wiresOf, replaceAt, List.append_assoc]
        refine ⟨by simp, by simp, ?_⟩
        rw [length_itemsFrom, List.filter_append, List.filter_cons,
          List.filter_eq_nil_iff.2 (fun d hd => by simp [wiresOf_isWires _ d hd]),
          List.filter_eq_nil_iff.2 (fun d hd => by simp [wiresOf_isWires _ d hd])]
        simp [Component.isWires]
      | plumbing p =>
        have hnw : ∀ q : P.Ar, valid [Component.plumbing q] = true →
            (itemsFrom 0 [Component.plumbing q]).length = 1 := by
          intro q hq
          simp [valid, Component.isBox] at hq ⊢
          simp [itemsFrom, Component.isWires, hq.2]
        simp only [decodeInside] at hv ⊢
        split
        · rename_i he
          simp only [Bool.and_eq_true, List.isEmpty_iff] at he
          simp only [replaceAt, he.1, he.2] at *
          exact ⟨by simp, by simp, hnw _ (by simpa [he.1, he.2] using hv)⟩
        · rename_i he
          rw [ite_eq_right he] at hv
          refine ⟨?_, ?_, hnw _ hv⟩
          · simp only [domOf_cons, domOf_nil, List.append_nil, Component.dom, replaceAt,
              Plumbing.dom_tensor, P.tensorOb, Ty.tensor_inside, Ty.ofList_inside]
            simp
          · simp only [codOf_cons, codOf_nil, List.append_nil, Component.cod, Component.dom,
              replaceAt, Plumbing.cod_tensor, P.tensorOb, Ty.tensor_inside, Ty.ofList_inside]
            simp
    · cases h

end Layer

/-- The word reached by rewriting each item in turn, from `Y`. -/
def foldItems (Y : List S.Ob) (boxes_and_offsets : List (Layer.Component P × Nat)) : List S.Ob :=
  boxes_and_offsets.foldl (fun Y i => replaceAt Y i.2 i.1.dom.length i.1.cod.inside) Y

namespace Layer

  theorem foldItems_itemsFrom (Pre : List S.Ob) (cs : List (Component P)) :
      foldItems (Pre ++ domOf cs) (itemsFrom Pre.length cs) = Pre ++ codOf cs := by
    induction cs generalizing Pre with
    | nil => simp [itemsFrom, foldItems]
    | cons d ds ih =>
      by_cases hd : d.isWires = true
      · have := ih (Pre ++ d.dom.inside)
        simp only [List.length_append, List.append_assoc] at this
        simp only [itemsFrom, hd, ite_true, domOf_cons, codOf_cons, Ty.length]
        rw [this, Component.dom_eq_cod hd]
      · have := ih (Pre ++ d.cod.inside)
        simp only [List.length_append, List.append_assoc] at this
        simp only [itemsFrom, hd, Bool.false_eq_true, ite_false, domOf_cons, codOf_cons,
          foldItems, List.foldl_cons, Ty.length] at this ⊢
        rw [show Pre ++ (d.dom.inside ++ domOf ds) = Pre ++ d.dom.inside ++ domOf ds by simp,
          replaceAt_eq rfl rfl]
        simpa [Ty.length] using this

  theorem foldItems_items (l : Layer P) : foldItems l.dom.inside l.boxes_and_offsets = l.cod.inside := by
    simpa [dom_inside, cod_inside, boxes_and_offsets] using foldItems_itemsFrom [] l.inside

end Layer

namespace Diagram
  variable [DecidableEq S.Ob]

  theorem ofLayers?_eq_some {X : Ty S} {ls : List (Layer P)} {d : Diagram P}
      (h : ofLayers? X ls = some d) : d.dom = X ∧ d.inside = ls := by
    unfold ofLayers? at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

  omit [DecidableEq S.Ob] in
  theorem decode?_go {Y : Ty S} {boxes_and_offsets : List (Layer.Component P × Nat)} {ls : List (Layer P)}
      (h : decode?.go Y boxes_and_offsets = some ls) : (∀ l ∈ ls, l.boxes_and_offsets.length = 1) ∧
        ls.length = boxes_and_offsets.length ∧ (Cat.codFrom (Layer.graph P) Y ls).inside = foldItems Y.inside boxes_and_offsets := by
    induction boxes_and_offsets generalizing Y ls with
    | nil => simp [decode?.go] at h; subst h; simp [Cat.codFrom, foldItems]
    | cons i boxes_and_offsets ih =>
      obtain ⟨c, off⟩ := i
      simp only [decode?.go, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨l, hl, ls', hls', rfl⟩ := h
      obtain ⟨-, hcod, hone⟩ := Layer.decode_layer?_boundary hl
      obtain ⟨h1, h2, h3⟩ := ih hls'
      refine ⟨by simpa [hone] using h1, by simp [h2], ?_⟩
      simp only [Cat.codFrom, foldItems, List.foldl_cons] at h3 ⊢
      rw [h3, hcod]

  theorem decode?_spec {X : Ty S} {boxes_and_offsets : List (Layer.Component P × Nat)} {d : Diagram P}
      (h : decode? X boxes_and_offsets = some d) : d.dom = X ∧ decode?.go X boxes_and_offsets = some d.inside ∧
        d.isStaircase = true ∧ d.length = boxes_and_offsets.length ∧ d.cod.inside = foldItems X.inside boxes_and_offsets := by
    simp only [decode?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ls, hls, hd⟩ := h
    obtain ⟨rfl, hin⟩ := ofLayers?_eq_some hd
    obtain ⟨h1, h2, h3⟩ := decode?_go hls
    refine ⟨rfl, hin ▸ hls, ?_, by simp [length, hin, h2], ?_⟩
    · simp [isStaircase, hin]; intro l hl; simp [h1 l hl]
    · rw [← h3, ← hin]; rfl

  omit [DecidableEq S.Ob] in
  /-- The boxes_and_offsets of composable layers rewrite their domain into their codomain. -/
  theorem foldItems_layers {X : Ty S} {ls : List (Layer P)} (h : Cat.Composable (Layer.graph P) X ls) :
      foldItems X.inside (ls.flatMap Layer.boxes_and_offsets) = (Cat.codFrom (Layer.graph P) X ls).inside := by
    induction ls generalizing X with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨hX, h⟩ := h
      simp only [List.flatMap_cons, foldItems, List.foldl_append] at ih ⊢
      have : l.dom = X := hX
      subst this
      rw [show List.foldl _ l.dom.inside l.boxes_and_offsets = l.cod.inside from Layer.foldItems_items l]
      exact ih h

end Diagram

/-! ## Splitting into staircases always decodes

Each item of a layer sits on the wires it rewrites, and an item that is not
wires decodes to a layer: a box between wires always, plumbing because wires
beside it leave it plumbing that is not wires (`Plumbing.whiskerLeft_ne_id`
and `whiskerRight_ne_id`). So the decoded layers compose. -/

namespace Layer

  theorem zip_all_of_isChain : ∀ {cs : List (Component P)},
      cs.IsChain (fun a b => a.isBox ∨ b.isBox) →
      (cs.zip cs.tail).all (fun (a, b) => a.isBox || b.isBox) = true
    | [], _ => rfl
    | [_], _ => rfl
    | a :: b :: t, h => by
      rw [List.isChain_cons_cons] at h
      have ih := zip_all_of_isChain h.2
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ih ⊢
      exact ⟨by simpa using h.1, ih⟩

  theorem wires_isEmpty {xs : List S.Ob} (h : xs ≠ []) :
      (Component.wires (Ty.ofList xs) : Component P).isEmpty = false := by
    simp only [Component.wires, Component.isEmpty, decide_eq_false_iff_not]
    intro e
    have := congrArg (fun p => (P.dom p).inside) e
    simp at this
    exact h this

  /-- A box between wires is a layer. -/
  theorem valid_box (b : S.Box) (xs ys : List S.Ob) :
      valid (wiresOf xs ++ Component.box b :: wiresOf ys : List (Component P)) = true := by
    have hw : ∀ zs : List S.Ob, ∀ c ∈ (wiresOf zs : List (Component P)),
        c.isEmpty = false ∧ c.isBox = false := by
      intro zs c hc
      unfold wiresOf at hc
      split at hc
      · simp at hc
      · rename_i hz
        rw [List.mem_singleton] at hc
        subst hc
        exact ⟨wires_isEmpty (by simpa using hz), rfl⟩
    have hlen : ∀ zs : List S.Ob, (wiresOf zs : List (Component P)).length ≤ 1 := by
      intro zs; unfold wiresOf; split <;> simp
    have hchain : (wiresOf xs ++ Component.box b :: wiresOf ys : List (Component P)).IsChain
        (fun a b => a.isBox ∨ b.isBox) := by
      rw [List.isChain_split]
      constructor
      · match (wiresOf xs : List (Component P)), hlen xs with
        | [], _ => exact List.isChain_singleton _
        | [_], _ => exact List.IsChain.cons_cons (.inr rfl) (List.isChain_singleton _)
      · match (wiresOf ys : List (Component P)), hlen ys with
        | [], _ => exact List.isChain_singleton _
        | [_], _ => exact List.IsChain.cons_cons (.inl rfl) (List.isChain_singleton _)
    simp only [valid, zip_all_of_isChain hchain, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
      List.any_eq_true, List.all_eq_true]
    refine ⟨fun c hc => ?_, .inl ⟨.box b, by simp, rfl⟩⟩
    rcases List.mem_append.1 hc with hc | hc
    · simp [(hw xs c hc).1]
    · rcases List.mem_cons.1 hc with rfl | hc
      · rfl
      · simp [(hw ys c hc).1]

  theorem decode_layer?_box (X : Ty S) (b : S.Box) (off : Nat) :
      ∃ l, decode_layer? X (.box b) off = (some l : Option (Layer P)) := by
    unfold decode_layer?
    split
    · exact ⟨_, rfl⟩
    · rename_i h; exact absurd (valid_box b _ _) h

  /-- One plumbing arrow that is not wires is a layer. -/
  theorem valid_plumbing {q : P.Ar} (h : q ≠ P.id (P.dom q)) :
      valid [Component.plumbing q] = true := by
    have hne : (Component.plumbing q : Component P).isEmpty = false := by
      simp only [Component.isEmpty, decide_eq_false_iff_not]
      rintro rfl
      exact h (by rw [Plumbing.dom_id])
    simp [valid, hne, h, Component.isBox]

  /-- Wires on either side of plumbing that is not wires leave it so. -/
  theorem whisker_ne_id {p : P.Ar} (h : p ≠ P.id (P.dom p)) (L R : Ty S) :
      (P.category.tensor (P.category.id L) (P.category.tensor ⟨p, rfl, rfl⟩ (P.category.id R))).val ≠
        P.id (P.dom (P.category.tensor (P.category.id L)
          (P.category.tensor ⟨p, rfl, rfl⟩ (P.category.id R))).val) := by
    have e : (P.category.tensor (P.category.id L)
        ⟨(P.category.tensor ⟨p, rfl, rfl⟩ (P.category.id R)).val, rfl, rfl⟩).val =
        (P.category.tensor (P.category.id L) (P.category.tensor ⟨p, rfl, rfl⟩ (P.category.id R))).val := by
      simp only [Plumbing.tensor_val]
    rw [← e]
    exact P.whiskerLeft_ne_id L _ (P.whiskerRight_ne_id R p h)

  /-- An item that is not wires decodes to a layer, wherever it sits. -/
  theorem decode_layer?_isSome {X : Ty S} {c : Component P} (hc : c.isWires = false) (off : Nat) :
      ∃ l, decode_layer? X c off = some l := by
    cases c with
    | box b => exact decode_layer?_box X b off
    | plumbing p =>
      have hp : p ≠ P.id (P.dom p) := by simpa [Component.isWires] using hc
      unfold decode_layer?
      split
      · exact ⟨_, rfl⟩
      · rename_i hv
        exfalso; apply hv
        simp only [decodeInside]
        split
        · exact valid_plumbing hp
        · exact valid_plumbing (whisker_ne_id hp _ _)

  theorem isWires_of_mem_itemsFrom : ∀ {n : Nat} {cs : List (Component P)}
      {i : Component P × Nat}, i ∈ itemsFrom n cs → i.1.isWires = false
    | _, [], _, h => by simp [itemsFrom] at h
    | n, c :: cs, i, h => by
      by_cases hw : c.isWires = true
      · simp only [itemsFrom, hw, ite_true] at h; exact isWires_of_mem_itemsFrom h
      · simp only [itemsFrom, hw, Bool.false_eq_true, ite_false, List.mem_cons] at h
        rcases h with rfl | h
        · simpa using hw
        · exact isWires_of_mem_itemsFrom h

end Layer

theorem replaceAt_take_drop {α : Type} (W : List α) (o d : Nat) :
    replaceAt W o d ((W.drop o).take d) = W := by
  simp only [replaceAt]
  rw [← List.take_add, List.take_append_drop]

namespace Diagram

  /-- Items that fit the word `W`: each sits on the wires it rewrites. -/
  def Fits (W : List S.Ob) : List (Layer.Component P × Nat) → Prop
    | [] => True
    | (c, o) :: r => o + c.dom.length ≤ W.length ∧ (W.drop o).take c.dom.length = c.dom.inside ∧
        Fits (replaceAt W o c.dom.length c.cod.inside) r

  theorem fits_append : ∀ (W : List S.Ob) (I J : List (Layer.Component P × Nat)),
      Fits W (I ++ J) ↔ Fits W I ∧ Fits (foldItems W I) J
    | W, [], J => by simp [Fits, foldItems]
    | W, (c, o) :: I, J => by
      simp only [List.cons_append, Fits, fits_append _ I J, and_assoc]
      rfl

  theorem replaceAt_append_right {α : Type} {W V C : List α} {o d : Nat} (h : o + d ≤ W.length) :
      replaceAt (W ++ V) o d C = replaceAt W o d C ++ V := by
    simp only [replaceAt, List.take_append_of_le_length (by omega : o ≤ W.length),
      List.drop_append_of_le_length h, List.append_assoc]

  theorem replaceAt_append_left {α : Type} (U W C : List α) (o d : Nat) :
      replaceAt (U ++ W) (o + U.length) d C = U ++ replaceAt W o d C := by
    simp only [replaceAt, List.take_append, List.drop_append, List.append_assoc]
    rw [show o + U.length + d - U.length = o + d by omega, List.take_of_length_le (by omega),
      List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel]

  /-- Items fitting `W` fit `W ++ V`, leaving `V` alone. -/
  theorem fits_append_right (V : List S.Ob) : ∀ {W : List S.Ob} {I : List (Layer.Component P × Nat)},
      Fits W I → Fits (W ++ V) I ∧ foldItems (W ++ V) I = foldItems W I ++ V
    | _, [], _ => ⟨trivial, rfl⟩
    | W, (c, o) :: I, ⟨hle, hs, hI⟩ => by
      obtain ⟨h1, h2⟩ := fits_append_right V hI
      refine ⟨⟨by simp; omega, ?_, ?_⟩, ?_⟩
      · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
        exact hs
      · rw [replaceAt_append_right hle]; exact h1
      · simp only [foldItems, List.foldl_cons] at h2 ⊢
        rw [replaceAt_append_right hle]; exact h2

  /-- Items fitting `W`, shifted past `U`, fit `U ++ W`, leaving `U` alone. -/
  theorem fits_append_left (U : List S.Ob) : ∀ {W : List S.Ob} {I : List (Layer.Component P × Nat)},
      Fits W I → Fits (U ++ W) (I.map fun i => (i.1, i.2 + U.length)) ∧
        foldItems (U ++ W) (I.map fun i => (i.1, i.2 + U.length)) = U ++ foldItems W I
    | _, [], _ => ⟨trivial, rfl⟩
    | W, (c, o) :: I, ⟨hle, hs, hI⟩ => by
      obtain ⟨h1, h2⟩ := fits_append_left U hI
      refine ⟨⟨by simp; omega, ?_, ?_⟩, ?_⟩
      · rw [List.drop_append, show o + U.length - U.length = o by omega,
          List.drop_of_length_le (by omega), List.nil_append]
        exact hs
      · rw [replaceAt_append_left]; exact h1
      · simp only [foldItems, List.foldl_cons, List.map_cons] at h2 ⊢
        rw [replaceAt_append_left]; exact h2

  theorem fits_itemsFrom (Pre : List S.Ob) (cs : List (Layer.Component P)) :
      Fits (Pre ++ Layer.domOf cs) (Layer.itemsFrom Pre.length cs) := by
    induction cs generalizing Pre with
    | nil => simp [Layer.itemsFrom, Fits]
    | cons d ds ih =>
      by_cases hd : d.isWires = true
      · have := ih (Pre ++ d.dom.inside)
        simp only [List.length_append, List.append_assoc] at this
        simpa only [Layer.itemsFrom, hd, ite_true, Layer.domOf_cons, Ty.length] using this
      · have := ih (Pre ++ d.cod.inside)
        simp only [List.length_append, List.append_assoc] at this
        simp only [Layer.itemsFrom, hd, Bool.false_eq_true, ite_false, Layer.domOf_cons, Fits,
          Ty.length]
        refine ⟨by simp, by simp, ?_⟩
        rw [show Pre ++ (d.dom.inside ++ Layer.domOf ds) = Pre ++ d.dom.inside ++ Layer.domOf ds
          by simp, replaceAt_eq rfl rfl]
        simpa [Ty.length] using this

  theorem fits_layers : ∀ {X : Ty S} {ls : List (Layer P)}, Cat.Composable (Layer.graph P) X ls →
      Fits X.inside (ls.flatMap Layer.boxes_and_offsets)
    | _, [], _ => trivial
    | X, l :: ls, ⟨hX, h⟩ => by
      have : l.dom = X := hX
      subst this
      rw [List.flatMap_cons, fits_append, Layer.foldItems_items]
      exact ⟨by simpa [Layer.dom_inside, Layer.boxes_and_offsets] using fits_itemsFrom [] l.inside,
        fits_layers h⟩

  variable [DecidableEq S.Ob]

  /-- Items that fit, none of them wires, decode to layers that compose. -/
  theorem decode?_go_isSome : ∀ {Y : Ty S} {I : List (Layer.Component P × Nat)}, Fits Y.inside I →
      (∀ i ∈ I, i.1.isWires = false) →
      ∃ ls, decode?.go Y I = some ls ∧ Cat.Composable (Layer.graph P) Y ls
    | _, [], _, _ => ⟨[], rfl, trivial⟩
    | Y, (c, o) :: I, ⟨_, hs, hr⟩, hw => by
      obtain ⟨l, hl⟩ := Layer.decode_layer?_isSome (X := Y) (hw (c, o) (by simp)) o
      obtain ⟨hd, hc, -⟩ := Layer.decode_layer?_boundary hl
      have hld : l.dom = Y := Ty.ext_inside (by rw [hd, ← hs, replaceAt_take_drop])
      obtain ⟨ls, hls, hcomp⟩ := decode?_go_isSome (Y := l.cod) (by rw [hc]; exact hr)
        (fun i hi => hw i (by simp [hi]))
      exact ⟨l :: ls, by simp [decode?.go, hl, hls], hld, hcomp⟩

  /-- Items that fit, none of them wires, decode: `Diagram.decode` raises
  nowhere else. -/
  theorem decode?_isSome_of_fits {X : Ty S} {I : List (Layer.Component P × Nat)}
      (h : Fits X.inside I) (hw : ∀ i ∈ I, i.1.isWires = false) : (decode? X I).isSome = true := by
    obtain ⟨ls, hls, hcomp⟩ := decode?_go_isSome h hw
    unfold decode?
    rw [hls]
    simp [ofLayers?, hcomp]
    rfl

  /-- Flattening the encoding always decodes. -/
  theorem to_staircases?_isSome (f : Diagram P) : (to_staircases? f).isSome = true :=
    decode?_isSome_of_fits (fits_layers f.composable) fun i hi => by
      obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 hi
      exact Layer.isWires_of_mem_itemsFrom hl

  theorem to_staircases?_eq (f : Diagram P) : to_staircases? f = some f.to_staircases := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (to_staircases?_isSome f)
    simp [to_staircases, hd]

  omit [DecidableEq S.Ob] in
  theorem cod_inside_eq (f : Diagram P) :
      f.cod.inside = (Cat.codFrom (Layer.graph P) f.dom f.inside).inside := rfl


end Diagram

namespace Layer

  theorem valid_of (l : Layer P) : valid l.inside = true := by
    obtain ⟨cs, hne, hsep, hbox⟩ := l
    simp only [valid, hne, Bool.true_and, Bool.and_eq_true]
    refine ⟨zip_all_of_isChain hsep, ?_⟩
    rcases hbox with h | ⟨p, rfl, hp⟩
    · simp [h]
    · simp [hp]

  theorem ext_inside {l m : Layer P} (h : l.inside = m.inside) : l = m := by
    obtain ⟨a, _, _, _⟩ := l
    obtain ⟨b, _, _, _⟩ := m
    change a = b at h
    subst h; rfl

  theorem isBox_of_isWires {c : Component P} (h : c.isWires = true) : c.isBox = false := by
    cases c <;> simp_all [Component.isWires, Component.isBox]

  theorem length_le_one_of_isChain {pre : List (Component P)} (hw : ∀ d ∈ pre, d.isWires = true)
      {rest : List (Component P)} (h : (pre ++ rest).IsChain (fun a b => a.isBox ∨ b.isBox)) :
      pre.length ≤ 1 := by
    match pre, hw, h with
    | [], _, _ => simp
    | [_], _, _ => simp
    | a :: b :: t, hw, h =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
      rcases h.1 with h | h
      · simp [isBox_of_isWires (hw a (by simp))] at h
      · simp [isBox_of_isWires (hw b (by simp))] at h

  /-- Wires that are a layer's: at most one component, of nonempty type. -/
  theorem wiresOf_domOf [P.Discrete] {pre : List (Component P)} (hw : ∀ d ∈ pre, d.isWires = true)
      (hne : pre.all (!·.isEmpty) = true) (hl : pre.length ≤ 1) : wiresOf (domOf pre) = pre := by
    match pre, hw, hne, hl with
    | [], _, _, _ => rfl
    | [.box _], hw, _, _ => simp [Component.isWires] at hw
    | [.plumbing p], _, hne, _ =>
      have hp := Plumbing.Discrete.eq_id p
      have hd : (P.dom p).inside ≠ [] := by
        intro he
        have : P.dom p = Ty.unit := Ty.ext_inside he
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, Component.isEmpty, decide_eq_false_iff_not] at hne
        rw [this] at hp
        exact hne hp
      simp only [domOf_cons, domOf_nil, List.append_nil, Component.dom, wiresOf,
        List.isEmpty_iff, hd, ite_false, Component.wires, Ty.ofList_self]
      rw [← hp]

  /-- With discrete plumbing, a layer of one item is the decoding of that item. -/
  theorem decode_layer?_self [P.Discrete] {l : Layer P} {c : Component P} {off : Nat}
      (h : l.boxes_and_offsets = [(c, off)]) : decode_layer? l.dom c off = some l := by
    obtain ⟨pre, post, hl, hc, hpre, hpost, hoff⟩ := itemsFrom_eq_singleton h
    simp only [Nat.zero_add] at hoff
    have hsep := l.separated
    have hne := l.nonempty
    rw [hl] at hsep hne
    have hpre1 := length_le_one_of_isChain hpre hsep
    have hpost1 : post.length ≤ 1 := by
      rw [List.isChain_split] at hsep
      exact length_le_one_of_isChain hpost (rest := []) (by simpa using hsep.2.tail)
    simp only [List.all_append, List.all_cons, Bool.and_eq_true] at hne
    cases c with
    | plumbing p => simp [Component.isWires, ← Plumbing.Discrete.eq_id p] at hc
    | box b =>
      have hdom : l.dom.inside = domOf pre ++ (Component.box b : Component P).dom.inside ++ domOf post := by
        simp [dom_inside, hl]
      have hins : decodeInside l.dom (.box b) off = l.inside := by
        simp only [decodeInside, hdom, Ty.length]
        rw [List.append_assoc, List.take_left' hoff, ← List.append_assoc,
          List.drop_left' (by simp [hoff]), wiresOf_domOf hpre hne.1 hpre1,
          wiresOf_domOf hpost hne.2.2 hpost1, hl]
      unfold decode_layer?
      split
      · exact congrArg some (ext_inside hins)
      · exact absurd (hins ▸ valid_of l) ‹_›

end Layer

namespace Layer

  theorem itemsFrom_wires_append {n : Nat} {cs ds : List (Component P)}
      (hw : ∀ d ∈ cs, d.isWires = true) :
      itemsFrom n (cs ++ ds) = itemsFrom (n + (domOf cs).length) ds := by
    induction cs generalizing n with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.cons_append, itemsFrom, hw c (by simp), ite_true]
      rw [ih (fun d hd => hw d (by simp [hd]))]
      simp [Ty.length, Nat.add_assoc]

  /-- A decoded box sits at its offset, when that is within the type. -/
  theorem decode_layer?_items {X : Ty S} {b : S.Box} {off : Nat} {l : Layer P}
      (h : decode_layer? X (.box b) off = some l) (hoff : off ≤ X.inside.length) :
      l.boxes_and_offsets = [(.box b, off)] := by
    unfold decode_layer? at h
    split at h
    · cases h
      simp only [boxes_and_offsets, ofComponents_inside, decodeInside]
      rw [itemsFrom_wires_append (wiresOf_isWires _), domOf_wiresOf]
      simp only [itemsFrom, Component.isWires, Bool.false_eq_true, ite_false, List.cons.injEq,
        Prod.mk.injEq, true_and, Nat.zero_add, List.length_take]
      exact ⟨by omega, itemsFrom_eq_nil.2 (wiresOf_isWires _)⟩
    · cases h

  theorem isBox_of_items [P.Discrete] {l : Layer P} {c : Component P} {off : Nat}
      (h : l.boxes_and_offsets = [(c, off)]) : ∃ b, c = .box b := by
    obtain ⟨-, -, -, hc, -⟩ := itemsFrom_eq_singleton h
    cases c with
    | box b => exact ⟨b, rfl⟩
    | plumbing p => simp [Component.isWires, ← Plumbing.Discrete.eq_id p] at hc

end Layer

namespace Diagram

  variable [DecidableEq S.Ob]

  theorem decode?_go_two {X : Ty S} {a b : Layer.Component P × Nat} {ls : List (Layer P)}
      (h : decode?.go X [a, b] = some ls) : ∃ m0 m1, ls = [m0, m1] ∧
        Layer.decode_layer? X a.1 a.2 = some m0 ∧ Layer.decode_layer? m0.cod b.1 b.2 = some m1 := by
    simp only [decode?.go, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨m0, h0, ls', ⟨m1, h1, ls'', rfl, rfl⟩, rfl⟩ := h
    exact ⟨m0, m1, rfl, h0, h1⟩

  theorem decode?_pair [P.Discrete] {l0 l1 : Layer P} (hc : l1.dom = l0.cod)
      {c0 c1 : Layer.Component P} {off0 off1 : Nat}
      (h0 : l0.boxes_and_offsets = [(c0, off0)]) (h1 : l1.boxes_and_offsets = [(c1, off1)]) :
      decode? l0.dom [(c0, off0), (c1, off1)] = some ⟨l0.dom, [l0, l1], ⟨rfl, hc, trivial⟩⟩ := by
    have h1' := Layer.decode_layer?_self h1
    rw [hc] at h1'
    simp only [decode?, decode?.go, Layer.decode_layer?_self h0, h1', Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]
    unfold ofLayers?
    rw [dite_eq_left ⟨rfl, hc, trivial⟩]

end Diagram


/-! ## Staircases are the encoding of diagrams on wires

A diagram whose plumbing is wires has only boxes for boxes_and_offsets, and its boxes_and_offsets
fit its domain, so they are a `Staircase.Diagram`, the encoding its
coherence theorem is about. -/

namespace Diagram

  /-- The boxes of a list of boxes_and_offsets, at their offsets. -/
  def boxItems : List (Item P) → List (S.Box × Nat)
    | [] => []
    | (.box b, o) :: r => (b, o) :: boxItems r
    | (.plumbing _, _) :: r => boxItems r

  theorem staircase_fits [DecidableEq S.Ob] :
      ∀ {W : List S.Ob} {I : List (Item (Plumbing.ty S))}, Fits W I →
      (∀ i ∈ I, i.1.isWires = false) → Staircase.Fits W (boxItems I)
    | _, [], _, _ => trivial
    | W, (.box b, o) :: r, ⟨hle, hs, hr⟩, hw => by
      simp only [Layer.Component.dom, Layer.Component.cod, Ty.length, Ty.ofList_inside] at hle hs hr
      refine ⟨hle, ?_, ?_⟩
      · have h := replaceAt_take_drop W o (S.dom b).length
        rw [hs] at h
        exact h
      · exact staircase_fits hr fun i hi => hw i (by simp [hi])
    | _, (.plumbing p, o) :: r, _, hw => by
      have := hw (.plumbing p, o) (by simp)
      exact absurd (decide_eq_true (Plumbing.Discrete.eq_id p)) (by
        simpa [Layer.Component.isWires] using this)

  /-- The boxes_and_offsets of every layer, in order. -/
  def itemList (g : Diagram P) : List (Layer.Component P × Nat) := g.inside.flatMap Layer.boxes_and_offsets

  /-- `Diagram.encode` of a diagram on wires, flattened: its staircase. -/
  def toStaircase [DecidableEq S.Ob] (f : Diagram (Plumbing.ty S)) : Staircase.Diagram S :=
    ⟨f.dom.inside, boxItems f.itemList, staircase_fits (fits_layers f.composable) fun i hi => by
      obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 hi
      exact Layer.isWires_of_mem_itemsFrom hl⟩

end Diagram

end DisCoLean.Monoidal
