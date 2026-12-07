import DisCoLean.Balanced.Signature
import DisCoLean.Braided.Layer

namespace DisCoLean.Balanced

abbrev Layer (S : Monoidal.Signature) [DecidableEq S.Ob] := Braided.Layer (signature S)

end DisCoLean.Balanced
