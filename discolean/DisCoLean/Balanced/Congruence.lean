import DisCoLean.Balanced.Diagram

namespace DisCoLean.Balanced.Diagram

  variable {S : Monoidal.Signature} [DecidableEq S.Ob]

  instance setoid : Setoid (Diagram S) :=
    inferInstanceAs (Setoid (Braided.Diagram (signature S)))

  theorem cast_respects {f g : Braided.Diagram S} (h : f ≈ g) :
      (cast f).val ≈ (cast g).val := sorry

end DisCoLean.Balanced.Diagram
