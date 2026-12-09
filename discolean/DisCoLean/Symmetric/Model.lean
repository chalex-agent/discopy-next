import DisCoLean.Symmetric.Congruence
import DisCoLean.ABC.Structural

namespace DisCoLean.Symmetric.Diagram

  variable {S : Monoidal.Signature} [DecidableEq S.Ob]

  def symmetricCategory : ABC.SymmetricCategory (Monoidal.Ty S) (Diagram S) where
    toBalancedCategory := {
      toBraidedCategory := braidedCategory
      twist := twist
      twist_inverse := twist }
    swap := braid

  def model : ABC.SymmetricCategory.Model (Monoidal.Ty S) (Diagram S) where
    toSymmetricCategory := symmetricCategory
    toSetoid := setoid
    equiv_boundary := sorry

  abbrev Laws := (model (S := S)).Laws

  theorem model_laws : (model (S := S)).Laws := sorry

  /-- Region typing enriches the same permutation layers and preserves this
  level's relation, rather than accidentally reverting to interchange only. -/
  def colouredModel (C : Monoidal.Colouring S) : ABC.Category.Model C.Ty
      (Monoidal.Colouring.Diagram C (Plumbing.permutation S)) :=
    Monoidal.Colouring.Diagram.model (model (S := S)).toSetoid

end DisCoLean.Symmetric.Diagram
