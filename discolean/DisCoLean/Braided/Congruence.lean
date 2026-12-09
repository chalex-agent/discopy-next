import DisCoLean.Braided.Diagram

namespace DisCoLean.Braided.Diagram

  open Monoidal (Signature Ty Plumbing)
  variable {S : Signature} [DecidableEq S.Ob]

  instance setoid : Setoid (Diagram S) :=
    inferInstanceAs (Setoid (Monoidal.Diagram (Plumbing.braidWord S)))

  theorem cast_respects {f g : Monoidal.Diagram (Plumbing.ty S)} (h : f ≈ g) :
      (cast f).val ≈ (cast g).val := sorry

  /-- This relation does not silently add the naturality Python declares broken.
  Not proved, and false for this relation: braid words are not discrete, and
  whiskering merges the wires beside a braid word into it, as Python's
  `BraidWord.tensor` does, so no box interchanges past it. Python's
  `BraidWord(X @ X, [1]) @ Y` does not interchange with `g` on `Y` either. -/
  theorem monoidalLaws : ABC.MonoidalCategory.Laws (monoidalCategory (S := S)) := sorry

end DisCoLean.Braided.Diagram
