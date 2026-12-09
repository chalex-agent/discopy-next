import DisCoLean.Symmetric.Model

namespace DisCoLean.Symmetric.Diagram

  variable {S : Monoidal.Signature} [DecidableEq S.Ob]

  /-- Finite hypergraph comparison, separately from raw syntactic equality.
  The implementation is a stub; there is no fictitious normaliser instance. -/
  instance [DecidableEq S.Box] : DecidableRel (α := Diagram S) (· ≈ ·) := sorry

  def equiv? [DecidableEq S.Box] (f g : Diagram S) : Bool := decide (f ≈ g)

  theorem equiv?_correct [DecidableEq S.Box] (f g : Diagram S) :
      equiv? f g = true ↔ f ≈ g := by simp [equiv?]

end DisCoLean.Symmetric.Diagram
