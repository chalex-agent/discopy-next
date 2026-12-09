import DisCoLean.Symmetric.Plumbing

namespace DisCoLean.Symmetric

open Monoidal (Signature Ty Plumbing)
variable {S : Signature} [DecidableEq S.Ob]

abbrev Layer (S : Signature) [DecidableEq S.Ob] :=
  Monoidal.Layer (Plumbing.permutation S)

namespace Layer

  abbrev Component (S : Signature) [DecidableEq S.Ob] :=
    Monoidal.Layer.Component (Plumbing.permutation S)

  namespace Component

    def wires (X : Ty S) : Component S := Monoidal.Layer.Component.wires X
    def box (b : S.Box) : Component S := Monoidal.Layer.Component.box b

    def permutation (p : Permutation S)
        (_nonidentity : p ≠ Permutation.id p.dom := by typecheck) : Component S := .plumbing p

    def swap (s : Swap S) : Component S := .plumbing s.val

  end Component

  def ofComponents (inside : List (Component S))
      (valid : Monoidal.Layer.valid inside = true := by typecheck) : Layer S :=
    Monoidal.Layer.ofComponents inside valid

end Layer
end DisCoLean.Symmetric
