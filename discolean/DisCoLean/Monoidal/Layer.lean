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

/-- Whiskering bundles the boundary witnesses with the resulting layer. -/
def whiskerLeft (X : Ty S) (l : Layer P) :
    CategoryTheory.ArrowBoundary.Hom (boundary (P := P)) (X.tensor l.dom) (X.tensor l.cod) := sorry

def whiskerRight (l : Layer P) (X : Ty S) :
    CategoryTheory.ArrowBoundary.Hom (boundary (P := P)) (l.dom.tensor X) (l.cod.tensor X) := sorry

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

abbrev graph (P : Plumbing S) : Cat.Graph := ⟨Ty S, Layer P, dom, cod⟩

end Layer
end DisCoLean.Monoidal
