import DisCoLean.Braided.Plumbing

namespace DisCoLean.Braided

open Monoidal (Signature Ty Plumbing)
variable {S : Signature} [DecidableEq S.Ob]

abbrev Layer (S : Signature) [DecidableEq S.Ob] :=
  Monoidal.Layer (Plumbing.braidWord S)

namespace Layer

  abbrev Component (S : Signature) [DecidableEq S.Ob] :=
    Monoidal.Layer.Component (Plumbing.braidWord S)

  namespace Component

    def wires (X : Ty S) : Component S := Monoidal.Layer.Component.wires X
    def box (b : S.Box) : Component S := Monoidal.Layer.Component.box b

    def braidWord (b : BraidWord S)
        (_nonidentity : b ≠ BraidWord.id b.dom := by typecheck) : Component S := .plumbing b

    def braid (b : Braid S) : Component S := .plumbing b.val

  end Component

  def ofComponents (inside : List (Component S))
      (valid : Monoidal.Layer.valid inside = true := by typecheck) : Layer S :=
    Monoidal.Layer.ofComponents inside valid

end Layer
end DisCoLean.Braided
