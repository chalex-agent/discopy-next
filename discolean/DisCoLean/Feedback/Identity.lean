import DisCoLean.Feedback.Term

/-!
# The terms have identities

The equations of `DisCoLean.Feedback.Term` ask for an identity on a positive
object and on a negative one. They give one on every pair: the identity of
the positive object whiskered by the negative one, `Term.identity`, is a unit
for every term from or to the pair, `Eqv.identity_comp` and
`Eqv.comp_identity`, well typed or not. So the compact semicategory a
feedback category generates is a category.

The proof is by induction on the term. The identity of the unit is the same
positive and negative, `Eqv.neg_id_unit`, by the cup of the unit. The
identity of a tensor is the whiskering of one, `Eqv.identity_whisk`. The
identities are natural, `Eqv.identity_nat`, an instance of the naturality of
whiskering, which takes the one before a cup or after a cap to that of the
unit.
-/

namespace DisCoLean.Feedback

universe u v

open DisCoLean.Cat DisCoLean.Monoidal

variable {C : StrictFeedback.{u, v}}

/-- The identity of a pair of objects: that of the positive one, whiskered by
the negative one. -/
def Term.identity (X : C.Ob × C.Ob) : Term C := .whisk C.unit X.2 (.pos (C.id X.1))

namespace Term

theorem dom_identity (X : C.Ob × C.Ob) : (identity X).dom = X := by
  simp only [identity, dom]; typing

theorem cod_identity (X : C.Ob × C.Ob) : (identity X).cod = X := by
  simp only [identity, cod]; typing

theorem wellTyped_identity (X : C.Ob × C.Ob) : (identity X).WellTyped := trivial

end Term

namespace Eqv

/-- The identity of a positive object is that of `C`. -/
theorem identity_pos (X : C.Ob) : Eqv C (Term.identity (X, C.unit)) (Term.pos (C.id X)) :=
  .whisk_unit _

/-- The identity of the unit is the same positive and negative. -/
theorem neg_id_unit : Eqv C (Term.neg (C.id C.unit)) (Term.pos (C.id C.unit)) := by
  have slide := Eqv.cup_nat (C := C) (C.id C.unit)
  rw [C.dom_id, C.cod_id] at slide
  have left : Eqv C
      (Term.comp (Term.whisk C.unit C.unit (Term.neg (C.id C.unit))) (Term.cup C.unit))
      (Term.neg (C.id C.unit)) :=
    (Eqv.comp (.whisk_unit _) .cup_unit).trans
      (.comp_pos_id _ C.unit (by simp only [Term.cod, C.dom_id]))
  have right : Eqv C
      (Term.comp (Term.whisk C.unit C.unit (Term.pos (C.id C.unit))) (Term.cup C.unit))
      (Term.pos (C.id C.unit)) :=
    (Eqv.comp (.whisk_unit _) .cup_unit).trans
      (.comp_pos_id _ C.unit (by simp only [Term.cod, C.cod_id]))
  exact left.symm.trans (slide.trans right)

/-- The identity of a negative object is that of `C`. -/
theorem identity_neg (Y : C.Ob) : Eqv C (Term.identity (C.unit, Y)) (Term.neg (C.id Y)) := by
  refine (Eqv.whisk C.unit Y neg_id_unit.symm).trans ?_
  have key := Eqv.whisk_neg (C := C) Y (C.id C.unit)
  rwa [C.whiskerLeft_id, C.tensor_unit] at key

/-- The identity of a tensor is the whiskering of one. -/
theorem identity_whisk (P N : C.Ob) (X : C.Ob × C.Ob) :
    Eqv C (Term.identity (C.tensor P X.1, C.tensor N X.2)) (Term.whisk P N (Term.identity X)) := by
  have inner := Eqv.whisk_pos (C := C) P (C.id X.1)
  rw [C.whiskerLeft_id] at inner
  have outer := Eqv.whisk_whisk (C := C) C.unit (C.tensor N X.2) P C.unit (Term.pos (C.id X.1))
  rw [C.unit_tensor, C.tensor_unit] at outer
  have whisked := Eqv.whisk_whisk (C := C) P N C.unit X.2 (Term.pos (C.id X.1))
  rw [C.tensor_unit] at whisked
  exact ((Eqv.whisk C.unit (C.tensor N X.2) inner.symm).trans outer).trans whisked.symm

/-- The identities are natural: one before a term is one after it. -/
theorem identity_nat (t : Term C) :
    Eqv C (Term.comp (Term.identity t.dom) t) (Term.comp t (Term.identity t.cod)) := by
  have key := Eqv.nat_pos (C := C) (C.id C.unit) t
  rw [C.id_whiskerRight, C.id_whiskerRight, C.unit_tensor, C.unit_tensor, C.dom_id,
    C.cod_id] at key
  exact ((Eqv.comp (.refl _) (Eqv.whisk_unit t).symm).trans key).trans
    (.comp (.whisk_unit t) (.refl _))

/-- The identity of its domain before a term is the term. -/
theorem identity_comp (t : Term C) : Eqv C (Term.comp (Term.identity t.dom) t) t := by
  induction t with
  | pos f =>
    exact (Eqv.comp (identity_pos _) (.refl _)).trans (.pos_id_comp (.pos f) _ rfl)
  | neg f =>
    exact (Eqv.comp (identity_neg _) (.refl _)).trans (.neg_id_comp (.neg f) _ rfl)
  | cup X =>
    exact ((identity_nat (.cup X)).trans (.comp (.refl _) (identity_pos _))).trans
      (.comp_pos_id (.cup X) _ rfl)
  | cap X =>
    exact (Eqv.comp (identity_pos _) (.refl _)).trans (.pos_id_comp (.cap X) _ rfl)
  | comp t u ih _ => exact (Eqv.assoc _ _ _).symm.trans (.comp ih (.refl _))
  | whisk P N t ih =>
    refine (Eqv.comp (identity_whisk P N t.dom) (.refl _)).trans ?_
    exact (Eqv.whisk_comp P N _ t (Term.cod_identity _)).symm.trans (.whisk P N ih)

/-- A term before the identity of its codomain is the term. -/
theorem comp_identity (t : Term C) : Eqv C (Term.comp t (Term.identity t.cod)) t := by
  induction t with
  | pos f =>
    exact (Eqv.comp (.refl _) (identity_pos _)).trans (.comp_pos_id (.pos f) _ rfl)
  | neg f =>
    exact (Eqv.comp (.refl _) (identity_neg _)).trans (.comp_neg_id (.neg f) _ rfl)
  | cup X =>
    exact (Eqv.comp (.refl _) (identity_pos _)).trans (.comp_pos_id (.cup X) _ rfl)
  | cap X =>
    exact ((identity_nat (.cap X)).symm.trans (.comp (identity_pos _) (.refl _))).trans
      (.pos_id_comp (.cap X) _ rfl)
  | comp t u _ ih => exact (Eqv.assoc _ _ _).trans (.comp (.refl _) ih)
  | whisk P N t ih =>
    refine (Eqv.comp (.refl _) (identity_whisk P N t.cod)).trans ?_
    exact (Eqv.whisk_comp P N t _ (Term.dom_identity _).symm).symm.trans (.whisk P N ih)

end Eqv

end DisCoLean.Feedback
