import DisCoLean.Monoidal.Ty

namespace DisCoLean.Balanced

open Monoidal (Signature Ty)

/-- `balanced.Twist`: an atomic endomorphism, in either direction. -/
structure Twist (S : Signature) where
  dom : Ty S
  is_dagger : Bool
  atomic : dom.length = 1

namespace Twist

  variable {S : Signature}

  @[ext] theorem ext {t u : Twist S} (dom : t.dom = u.dom)
      (is_dagger : t.is_dagger = u.is_dagger) : t = u := by
    cases t; cases u; cases dom; cases is_dagger; rfl

  instance [DecidableEq S.Ob] : DecidableEq (Twist S) := fun t u =>
    if h : t.dom = u.dom ∧ t.is_dagger = u.is_dagger
    then isTrue (ext h.1 h.2)
    else isFalse (by rintro rfl; exact h ⟨rfl, rfl⟩)

  def ofAtom (dom : Ty S) (is_dagger : Bool := false)
      (atomic : dom.length = 1 := by typecheck) : Twist S := ⟨dom, is_dagger, atomic⟩

  def dagger (t : Twist S) : Twist S := ⟨t.dom, !t.is_dagger, t.atomic⟩

end Twist

/-- Only twists extend the supplied generator alphabet; crossings remain
plumbing and do not become a second kind of ordinary box. -/
abbrev Box (S : Signature) := S.Box ⊕ Twist S

abbrev signature (S : Signature) : Signature where
  Ob := S.Ob
  Box := Box S
  dom := fun b => match b with
    | .inl b => S.dom b
    | .inr t => t.dom.inside
  cod := fun b => match b with
    | .inl b => S.cod b
    | .inr t => t.dom.inside

end DisCoLean.Balanced
