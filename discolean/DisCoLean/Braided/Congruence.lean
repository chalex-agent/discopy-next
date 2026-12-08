import DisCoLean.Braided.Diagram

namespace DisCoLean.Braided.Diagram

open Monoidal (Signature Ty Plumbing)
variable {S : Signature} [DecidableEq S.Ob]

instance setoid : Setoid (Diagram S) :=
  inferInstanceAs (Setoid (Monoidal.Diagram (Plumbing.braidWord S)))

theorem cast_respects {f g : Monoidal.Diagram (Plumbing.ty S)} (h : f ≈ g) :
    (cast f).val ≈ (cast g).val := sorry

/-- This relation does not silently add the naturality Python declares broken.
Not proved: braid words are not discrete, and `Monoidal.Layer.whiskerRight`
merges the wires beside a braid into the braid word, so no box interchanges
past it and bifunctoriality fails for this relation. Python keeps
`Braid(X, X) @ Y` as a braid beside a wire, which a box does interchange
past; whiskering braid words needs to follow it first. -/
theorem monoidalLaws : ABC.MonoidalCategory.Laws (monoidalCategory (S := S)) := sorry

end DisCoLean.Braided.Diagram
