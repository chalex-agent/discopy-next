import DisCoLean.Cat.Arrow
import DisCoLean.ABC.Presentation

namespace DisCoLean.Cat.Arrow

  variable {G : Graph}

  /-- Free paths bundle literal equality with their operations. -/
  def model : ABC.Category.Model G.Ob (Arrow G) where
    toCategory := category
    toSetoid := setoid
    equiv_boundary := by rintro _ _ rfl; rfl

  theorem model_laws : (model (G := G)).Laws := laws

end DisCoLean.Cat.Arrow
