import DisCoLean.Braided.BraidWord

namespace DisCoLean.Braided

open Monoidal (Signature Ty Plumbing)

def Plumbing.braidWord (S : Signature) [DecidableEq S.Ob] : Plumbing S where
  Ar := BraidWord S
  category := {
    dom := BraidWord.dom
    cod := BraidWord.cod
    id X := ⟨BraidWord.id X, sorry⟩
    comp b c := ⟨BraidWord.compose b.val c.val (b.property.2.trans c.property.1.symm), sorry⟩
    tensor b c := ⟨BraidWord.tensor b.val c.val, sorry⟩
    tensorOb := Ty.tensor
    unitOb := Ty.unit
    tensorOb_assoc := sorry
    unitOb_tensor := sorry
    tensorOb_unit := sorry }
  tensorOb := rfl
  unitOb := rfl
  whiskerLeft_ne_id := sorry
  whiskerRight_ne_id := sorry

/-- Braid words are strict, as their tensor concatenates; not proved. -/
instance [DecidableEq S.Ob] : (Plumbing.braidWord S).Strict := ⟨sorry, sorry⟩

end DisCoLean.Braided
