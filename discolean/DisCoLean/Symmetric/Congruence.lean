import DisCoLean.Symmetric.Diagram

namespace DisCoLean.Symmetric.Diagram

  open Monoidal (Signature Ty Plumbing)
  variable {S : Signature} [DecidableEq S.Ob]

  /-- Structural equivalence, without quotienting the layer paths. -/
  instance setoid : Setoid (Diagram S) :=
    ⟨Relation.EqvGen (fun f g => g ∈ steps f), sorry⟩

  theorem cast_respects {f g : Monoidal.Diagram (Plumbing.ty S)} (h : f ≈ g) :
      (cast f).val ≈ (cast g).val := sorry

  theorem fromBraided_respects {f g : Braided.Diagram S} (h : f ≈ g) :
      (fromBraided f).val ≈ (fromBraided g).val := sorry

  theorem fromBalanced_respects {f g : Balanced.Diagram S} (h : f ≈ g) :
      (fromBalanced f).val ≈ (fromBalanced g).val := sorry

  theorem cast_comp (f g : Monoidal.Diagram (Plumbing.ty S)) (h : f.cod = g.dom) :
      (cast (f.comp g h)).val ≈
        (category.comp (cast f) ((cast g).cast h.symm rfl)).val := sorry

  theorem laws : ABC.MonoidalCategory.Laws (category (S := S)) := sorry

  theorem swap_swap (X Y : Ty S) :
      (category.comp (braid X Y) (braid Y X)).val ≈ id (X.tensor Y) := sorry

end DisCoLean.Symmetric.Diagram
