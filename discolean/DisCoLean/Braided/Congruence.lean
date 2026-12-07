import DisCoLean.Braided.Diagram

namespace DisCoLean.Braided.Diagram

open Monoidal (Signature Ty Plumbing)
variable {S : Signature} [DecidableEq S.Ob]

instance setoid : Setoid (Diagram S) :=
  inferInstanceAs (Setoid (Monoidal.Diagram (Plumbing.braidWord S)))

theorem cast_respects {f g : Monoidal.Diagram (Plumbing.ty S)} (h : f ≈ g) :
    (cast f).val ≈ (cast g).val := sorry

/-- This relation does not silently add the naturality Python declares broken. -/
theorem monoidalLaws : ABC.MonoidalCategory.Laws (monoidalCategory (S := S)) :=
  Monoidal.Diagram.laws

end DisCoLean.Braided.Diagram
