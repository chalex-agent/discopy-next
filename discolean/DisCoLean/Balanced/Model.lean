import DisCoLean.Balanced.Congruence
import DisCoLean.ABC.Structural

namespace DisCoLean.Balanced.Diagram

  variable {S : Monoidal.Signature} [DecidableEq S.Ob]

  def balancedCategory : ABC.BalancedCategory (Monoidal.Ty S) (Diagram S) where
    toBraidedCategory := category
    twist := twist
    twist_inverse := sorry

  def model : ABC.BalancedCategory.Model (Monoidal.Ty S) (Diagram S) where
    toBalancedCategory := balancedCategory
    toSetoid := setoid
    equiv_boundary := (Braided.Diagram.model (S := signature S)).equiv_boundary

  abbrev Laws := (model (S := S)).Laws

end DisCoLean.Balanced.Diagram
