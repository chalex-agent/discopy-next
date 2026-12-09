import Mathlib.Data.List.Chain
import DisCoLean.Monoidal.Plumbing

namespace DisCoLean.Monoidal

variable {S : Signature} {P : Plumbing S}

inductive Layer.Component (P : Plumbing S)
  | plumbing (p : P.Ar)
  | box (b : S.Box)

namespace Layer

  def Component.wires (X : Ty S) : Component P := .plumbing (P.id X)

  def Component.isBox : Component P → Bool
    | .box _ => true
    | .plumbing _ => false

  def Component.isEmpty : Component P → Bool
    | .plumbing p => p = P.id Ty.unit
    | .box _ => false

  def valid (inside : List (Component P)) : Bool :=
    inside.all (!·.isEmpty)
      && (inside.zip inside.tail).all (fun (a, b) => a.isBox || b.isBox)
      && (inside.any Component.isBox || match inside with
        | [.plumbing p] => decide (p ≠ P.id (P.dom p))
        | _ => false)

end Layer

/-- Python's normalised layer: no empty or adjacent plumbing, and a box
or a single nonidentity plumbing. These are invariant fields, not flags. -/
structure Layer (P : Plumbing S) where
  inside : List (Layer.Component P)
  nonempty : inside.all (!·.isEmpty) = true
  separated : inside.IsChain (fun a b => a.isBox ∨ b.isBox)
  hasBox : inside.any Layer.Component.isBox = true
    ∨ ∃ p, inside = [.plumbing p] ∧ p ≠ P.id (P.dom p)

namespace Layer

  theorem isChain_of_zip_all : ∀ {cs : List (Component P)},
      (cs.zip cs.tail).all (fun (a, b) => a.isBox || b.isBox) = true →
      cs.IsChain (fun a b => a.isBox ∨ b.isBox)
    | [], _ => List.IsChain.nil
    | [_], _ => List.isChain_singleton _
    | a :: b :: t, h => by
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
      rw [List.isChain_cons_cons]
      exact ⟨by simpa using h.1, isChain_of_zip_all (cs := b :: t) h.2⟩

  /-- The layer of a word that passes `valid`, Python's `Layer.__init__`. -/
  def ofComponents (inside : List (Component P))
      (h : valid inside = true := by typecheck) : Layer P :=
    ⟨inside,
      by simp only [valid, Bool.and_eq_true] at h; exact h.1.1,
      by simp only [valid, Bool.and_eq_true] at h; exact isChain_of_zip_all h.1.2,
      by
        simp only [valid, Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h.2 with hb | hp
        · exact .inl hb
        · split at hp
          · exact .inr ⟨_, rfl, by simpa using hp⟩
          · cases hp⟩

  def box (b : S.Box) : Layer P :=
    ⟨[.box b], rfl, List.isChain_singleton _, .inl rfl⟩

  def plumbing (p : P.Ar) (_nonidentity : p ≠ P.id (P.dom p) := by typecheck) : Layer P :=
    ⟨[.plumbing p], by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true',
        Component.isEmpty, decide_eq_false_iff_not]
      intro e
      exact _nonidentity (by rw [e, Plumbing.dom_id]),
      List.isChain_singleton _, .inr ⟨p, rfl, _nonidentity⟩⟩

  def Component.dom : Component P → Ty S
    | .plumbing p => P.dom p
    | .box b => Ty.ofList (S.dom b)

  def Component.cod : Component P → Ty S
    | .plumbing p => P.cod p
    | .box b => Ty.ofList (S.cod b)

  def dom (l : Layer P) : Ty S := l.inside.foldr (Ty.tensor ·.dom ·) Ty.unit
  def cod (l : Layer P) : Ty S := l.inside.foldr (Ty.tensor ·.cod ·) Ty.unit

  def boundary : CategoryTheory.ArrowBoundary (Ty S) (Layer P) := ⟨dom, cod⟩

  instance Component.decEq [DecidableEq S.Box] : DecidableEq (Component P)
    | .plumbing p, .plumbing q =>
      if h : p = q then isTrue (by subst h; rfl) else isFalse (fun e => h (by cases e; rfl))
    | .box a, .box b =>
      if h : a = b then isTrue (by subst h; rfl) else isFalse (fun e => h (by cases e; rfl))
    | .plumbing _, .box _ => isFalse (fun e => by cases e)
    | .box _, .plumbing _ => isFalse (fun e => by cases e)

  /-- Layers are equal when their words are: the other fields are proofs. -/
  instance [DecidableEq S.Box] : DecidableEq (Layer P) := fun l m =>
    if h : l.inside = m.inside then isTrue (by
      obtain ⟨a, _, _, _⟩ := l
      obtain ⟨b, _, _, _⟩ := m
      change a = b at h
      subst h; rfl)
    else isFalse (fun e => h (congrArg Layer.inside e))

  /-- The word of the domain of these components. -/
  def domOf (cs : List (Component P)) : List S.Ob := cs.flatMap (·.dom.inside)
  def codOf (cs : List (Component P)) : List S.Ob := cs.flatMap (·.cod.inside)

  theorem foldr_dom (cs : List (Component P)) :
      (cs.foldr (Ty.tensor ·.dom ·) Ty.unit).inside = domOf cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [domOf] at *; exact ih

  theorem foldr_cod (cs : List (Component P)) :
      (cs.foldr (Ty.tensor ·.cod ·) Ty.unit).inside = codOf cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [codOf] at *; exact ih

  theorem dom_inside (l : Layer P) : l.dom.inside = domOf l.inside := foldr_dom _
  theorem cod_inside (l : Layer P) : l.cod.inside = codOf l.inside := foldr_cod _

  @[simp] theorem domOf_nil : domOf ([] : List (Component P)) = [] := rfl
  @[simp] theorem codOf_nil : codOf ([] : List (Component P)) = [] := rfl
  @[simp] theorem domOf_cons (c : Component P) (cs) : domOf (c :: cs) = c.dom.inside ++ domOf cs := rfl
  @[simp] theorem codOf_cons (c : Component P) (cs) : codOf (c :: cs) = c.cod.inside ++ codOf cs := rfl
  @[simp] theorem domOf_append (cs ds : List (Component P)) : domOf (cs ++ ds) = domOf cs ++ domOf ds := by
    simp [domOf]
  @[simp] theorem codOf_append (cs ds : List (Component P)) : codOf (cs ++ ds) = codOf cs ++ codOf ds := by
    simp [codOf]

  /-- `X @ layer`, as `Layer.normalise` reads it: the wires `X` merge into
  the plumbing on the left of the layer, if any, and stand on their own
  before a box. -/
  def whiskerLeftInside (X : Ty S) : List (Component P) → List (Component P)
    | [] => [.wires X]
    | .box b :: cs => .wires X :: .box b :: cs
    | .plumbing p :: cs =>
      .plumbing (P.category.tensor (P.category.id X) ⟨p, rfl, rfl⟩).val :: cs

  /-- `layer @ X`, the same on the right. -/
  def whiskerRightInside (X : Ty S) : List (Component P) → List (Component P)
    | [] => [.wires X]
    | [.box b] => [.box b, .wires X]
    | [.plumbing p] => [.plumbing (P.category.tensor ⟨p, rfl, rfl⟩ (P.category.id X)).val]
    | c :: d :: cs => c :: whiskerRightInside X (d :: cs)

  theorem Component.isEmpty_eq_false {c : Component P} (h : c.dom.inside ≠ []) :
      c.isEmpty = false := by
    cases c with
    | box => rfl
    | plumbing p =>
      simp only [Component.isEmpty, decide_eq_false_iff_not]
      rintro rfl
      exact h (by simp [Component.dom, Plumbing.id])

  @[simp] theorem Component.dom_wires (X : Ty S) : (Component.wires (P := P) X).dom = X :=
    Plumbing.dom_id X
  @[simp] theorem Component.cod_wires (X : Ty S) : (Component.wires (P := P) X).cod = X :=
    Plumbing.cod_id X
  @[simp] theorem Component.isBox_wires (X : Ty S) : (Component.wires (P := P) X).isBox = false :=
    rfl

  theorem domOf_whiskerLeftInside (X : Ty S) (cs : List (Component P)) :
      domOf (whiskerLeftInside X cs) = X.inside ++ domOf cs := by
    match cs with
    | [] => simp [whiskerLeftInside]
    | .box _ :: _ => simp [whiskerLeftInside]
    | .plumbing p :: _ =>
      simp [whiskerLeftInside, Component.dom, P.tensorOb]

  theorem codOf_whiskerLeftInside (X : Ty S) (cs : List (Component P)) :
      codOf (whiskerLeftInside X cs) = X.inside ++ codOf cs := by
    match cs with
    | [] => simp [whiskerLeftInside]
    | .box _ :: _ => simp [whiskerLeftInside]
    | .plumbing p :: _ =>
      simp [whiskerLeftInside, Component.cod, P.tensorOb]

  theorem domOf_whiskerRightInside (X : Ty S) :
      ∀ cs : List (Component P), domOf (whiskerRightInside X cs) = domOf cs ++ X.inside
    | [] => by simp [whiskerRightInside]
    | [.box _] => by simp [whiskerRightInside]
    | [.plumbing p] => by simp [whiskerRightInside, Component.dom, P.tensorOb]
    | c :: d :: cs => by
      simp only [whiskerRightInside, domOf_cons, domOf_whiskerRightInside X (d :: cs),
        List.append_assoc]

  theorem codOf_whiskerRightInside (X : Ty S) :
      ∀ cs : List (Component P), codOf (whiskerRightInside X cs) = codOf cs ++ X.inside
    | [] => by simp [whiskerRightInside]
    | [.box _] => by simp [whiskerRightInside]
    | [.plumbing p] => by simp [whiskerRightInside, Component.cod, P.tensorOb]
    | c :: d :: cs => by
      simp only [whiskerRightInside, codOf_cons, codOf_whiskerRightInside X (d :: cs),
        List.append_assoc]

  theorem any_whiskerLeftInside (X : Ty S) (cs : List (Component P)) :
      (whiskerLeftInside X cs).any Component.isBox = cs.any Component.isBox := by
    match cs with
    | [] => rfl
    | .box _ :: _ => simp [whiskerLeftInside, Component.isBox]
    | .plumbing _ :: _ => simp [whiskerLeftInside, Component.isBox]

  theorem any_whiskerRightInside (X : Ty S) :
      ∀ cs : List (Component P),
        (whiskerRightInside X cs).any Component.isBox = cs.any Component.isBox
    | [] => rfl
    | [.box _] => by simp [whiskerRightInside, Component.isBox]
    | [.plumbing _] => by simp [whiskerRightInside, Component.isBox]
    | c :: d :: cs => by
      simp only [whiskerRightInside, List.any_cons, any_whiskerRightInside X (d :: cs)]

  theorem nonempty_whiskerLeftInside {X : Ty S} (hX : X.inside ≠ []) {cs : List (Component P)}
      (h : cs.all (!·.isEmpty) = true) : (whiskerLeftInside X cs).all (!·.isEmpty) = true := by
    have hw : (Component.wires (P := P) X).isEmpty = false :=
      Component.isEmpty_eq_false (by simpa using hX)
    match cs, h with
    | [], _ => simp [whiskerLeftInside, hw]
    | .box _ :: _, h => simp_all [whiskerLeftInside]
    | .plumbing p :: cs, h =>
      simp only [whiskerLeftInside, List.all_cons, Bool.and_eq_true] at h ⊢
      refine ⟨?_, h.2⟩
      rw [Component.isEmpty_eq_false (by simp [Component.dom, P.tensorOb, hX])]; rfl

  theorem nonempty_whiskerRightInside {X : Ty S} (hX : X.inside ≠ []) :
      ∀ {cs : List (Component P)}, cs.all (!·.isEmpty) = true →
        (whiskerRightInside X cs).all (!·.isEmpty) = true
    | [], _ => by
      simp [whiskerRightInside, Component.isEmpty_eq_false (c := Component.wires (P := P) X)
        (by simpa using hX)]
    | [.box b], _ => by
      simp [whiskerRightInside, Component.isEmpty_eq_false (c := Component.wires (P := P) X)
        (by simpa using hX), show (Component.box (P := P) b).isEmpty = false from rfl]
    | [.plumbing p], _ => by
      simp only [whiskerRightInside, List.all_cons, List.all_nil, Bool.and_true,
        Bool.not_eq_true']
      exact Component.isEmpty_eq_false (by simp [Component.dom, P.tensorOb, hX])
    | c :: d :: cs, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [whiskerRightInside, List.all_cons, Bool.and_eq_true]
      exact ⟨h.1, nonempty_whiskerRightInside hX (cs := d :: cs) (by simpa using h.2)⟩

  theorem separated_whiskerLeftInside (X : Ty S) {cs : List (Component P)}
      (h : cs.IsChain (fun a b => a.isBox ∨ b.isBox)) :
      (whiskerLeftInside X cs).IsChain (fun a b => a.isBox ∨ b.isBox) := by
    match cs, h with
    | [], _ => exact List.isChain_singleton _
    | .box _ :: _, h => exact List.IsChain.cons_cons (.inr rfl) h
    | .plumbing _ :: [], _ => exact List.isChain_singleton _
    | .plumbing _ :: d :: _, h =>
      simp only [whiskerLeftInside]
      rw [List.isChain_cons_cons] at h ⊢
      exact ⟨by simpa [Component.isBox] using h.1, h.2⟩

  /-- The head of a right whiskering is a box when the head before was. -/
  theorem head_whiskerRightInside (X : Ty S) (d : Component P) (cs : List (Component P)) :
      ∃ e rest, whiskerRightInside X (d :: cs) = e :: rest ∧ e.isBox = d.isBox := by
    match d, cs with
    | .box _, [] => exact ⟨_, _, rfl, rfl⟩
    | .plumbing _, [] => exact ⟨_, _, rfl, rfl⟩
    | d, e :: cs => exact ⟨d, whiskerRightInside X (e :: cs), by cases d <;> rfl, rfl⟩

  theorem separated_whiskerRightInside (X : Ty S) :
      ∀ {cs : List (Component P)}, cs.IsChain (fun a b => a.isBox ∨ b.isBox) →
        (whiskerRightInside X cs).IsChain (fun a b => a.isBox ∨ b.isBox)
    | [], _ => List.isChain_singleton _
    | [.box _], _ => List.IsChain.cons_cons (.inl rfl) (List.isChain_singleton _)
    | [.plumbing _], _ => List.isChain_singleton _
    | c :: d :: cs, h => by
      rw [List.isChain_cons_cons] at h
      have ih := separated_whiskerRightInside X (cs := d :: cs) h.2
      obtain ⟨e, rest, he, hb⟩ := head_whiskerRightInside X d cs
      simp only [whiskerRightInside]
      rw [he] at ih ⊢
      exact List.IsChain.cons_cons (by rw [hb]; exact h.1) ih

  /-- `X @ layer`: a layer again, on the domain and codomain tensored by
  `X`. A word of one plumbing arrow stays one, by `whiskerLeft_ne_id`. -/
  def whiskerLeft (X : Ty S) (l : Layer P) :
      CategoryTheory.ArrowBoundary.Hom (boundary (P := P)) (X.tensor l.dom) (X.tensor l.cod) :=
    if hX : X.inside = [] then
      ⟨l, by change l.dom = _; exact Ty.ext_inside (by simp [hX]),
        by change l.cod = _; exact Ty.ext_inside (by simp [hX])⟩
    else
      ⟨⟨whiskerLeftInside X l.inside, nonempty_whiskerLeftInside hX l.nonempty,
        separated_whiskerLeftInside X l.separated, by
          rcases l.hasBox with hb | ⟨p, hp, hne⟩
          · exact .inl (by rw [any_whiskerLeftInside]; exact hb)
          · rw [hp]; exact .inr ⟨_, rfl, P.whiskerLeft_ne_id X p hne⟩⟩,
        by change Layer.dom _ = _; exact Ty.ext_inside (by
          rw [dom_inside, Ty.tensor_inside, dom_inside]; exact domOf_whiskerLeftInside X l.inside),
        by change Layer.cod _ = _; exact Ty.ext_inside (by
          rw [cod_inside, Ty.tensor_inside, cod_inside]; exact codOf_whiskerLeftInside X l.inside)⟩

  /-- `layer @ X`. -/
  def whiskerRight (l : Layer P) (X : Ty S) :
      CategoryTheory.ArrowBoundary.Hom (boundary (P := P)) (l.dom.tensor X) (l.cod.tensor X) :=
    if hX : X.inside = [] then
      ⟨l, by change l.dom = _; exact Ty.ext_inside (by simp [hX]),
        by change l.cod = _; exact Ty.ext_inside (by simp [hX])⟩
    else
      ⟨⟨whiskerRightInside X l.inside, nonempty_whiskerRightInside hX l.nonempty,
        separated_whiskerRightInside X l.separated, by
          rcases l.hasBox with hb | ⟨p, hp, hne⟩
          · exact .inl (by rw [any_whiskerRightInside]; exact hb)
          · rw [hp]; exact .inr ⟨_, rfl, P.whiskerRight_ne_id X p hne⟩⟩,
        by change Layer.dom _ = _; exact Ty.ext_inside (by
          rw [dom_inside, Ty.tensor_inside, dom_inside]; exact domOf_whiskerRightInside X l.inside),
        by change Layer.cod _ = _; exact Ty.ext_inside (by
          rw [cod_inside, Ty.tensor_inside, cod_inside]; exact codOf_whiskerRightInside X l.inside)⟩

  abbrev graph (P : Plumbing S) : Cat.Graph := ⟨Ty S, Layer P, dom, cod⟩

end Layer
end DisCoLean.Monoidal
