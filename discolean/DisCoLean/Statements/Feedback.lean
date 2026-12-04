import DisCoLean.Feedback

/-!
# What is proved of the geometry of delayed interaction

A feedback category `C` generates a compact semicategory: its morphisms are
the terms of `DisCoLean.Feedback.Term` up to the equations `Eqv`, between
pairs of a positive and a negative object of `C`. The morphisms of `C` are
its positive morphisms and this inclusion is a fully faithful functor. The
definitions are restated by `rfl`, and `Audit.lean` covers this file. Nothing
here models a module of the Python: `discopy.interaction` is the geometry of
interaction of a traced category, with no delay.
-/

namespace DisCoLean.Statements.Feedback

open _root_.DisCoLean.Feedback _root_.DisCoLean.Feedback.Term

variable {C : StrictFeedback}

/-! ## Definitions -/

/-- The boundary of the generators: a positive morphism between positive
objects, a negative one between negative objects and reversed, the cup from
an object on both sides and the cap to it, delayed on the positive side. -/
theorem boundary_def (f : C.Hom) (X : C.Ob) :
    (pos f).dom = (C.dom f, C.unit) ∧ (pos f).cod = (C.cod f, C.unit)
    ∧ (neg f).dom = (C.unit, C.cod f) ∧ (neg f).cod = (C.unit, C.dom f)
    ∧ (cup X).dom = (X, X) ∧ (cup X).cod = (C.unit, C.unit)
    ∧ (cap X).dom = (C.unit, C.unit) ∧ (cap X).cod = (C.delayOb X, X) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The boundary of a composition and of a whiskering, by a positive and a
negative object on the left. -/
theorem boundary_comp_def (t u : Term C) (P N : C.Ob) :
    (comp t u).dom = t.dom ∧ (comp t u).cod = u.cod
    ∧ (whisk P N t).dom = (C.tensor P t.dom.1, C.tensor N t.dom.2)
    ∧ (whisk P N t).cod = (C.tensor P t.cod.1, C.tensor N t.cod.2) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A term runs on a morphism `ψ : P ⊗ Y⁺ ⟶ B ⊗ N ⊗ Y⁻` of `C`: a positive
morphism is composed before it and a negative one after it, a cup whiskers
it and a cap feeds it back. -/
theorem run_def (f ψ : C.Hom) (X B P N : C.Ob) :
    (pos f).run B P N ψ = C.comp (C.whiskerLeft P f) ψ
    ∧ (neg f).run B P N ψ = C.comp ψ (C.whiskerLeft (C.tensor B N) f)
    ∧ (cup X).run B P N ψ = C.whiskerRight ψ X
    ∧ (cap X).run B P N ψ = C.feedback P (C.tensor B N) X ψ := ⟨rfl, rfl, rfl, rfl⟩

/-- A composition runs its second term first, and a whiskered term runs with
more whiskered on its left. -/
theorem run_comp_def (t u : Term C) (ψ : C.Hom) (B P N P' N' : C.Ob) :
    (comp t u).run B P N ψ = t.run B P N (u.run B P N ψ)
    ∧ (whisk P' N' t).run B P N ψ = t.run B (C.tensor P P') (C.tensor N N') ψ :=
  ⟨rfl, rfl⟩

/-! ## Theorems -/

/-- The equations are between parallel terms, well typed together. -/
theorem eqv_parallel {t u : Term C} (eqv : Eqv C t u) :
    t.dom = u.dom ∧ t.cod = u.cod ∧ (t.WellTyped ↔ u.WellTyped) :=
  ⟨eqv.dom_eq, eqv.cod_eq, eqv.wellTyped_iff⟩

/-- The geometry of delayed interaction is sound: equal terms run the same.
A broken model would be one where a law of feedback is not used, e.g. a cap
that does not feed back. -/
theorem interaction_sound {t u : Term C} (eqv : Eqv C t u)
    (wellTyped : t.WellTyped) {B P N : C.Ob} {ψ : C.Hom}
    (dom_ψ : C.dom ψ = C.tensor P t.cod.1)
    (cod_ψ : C.cod ψ = C.tensor B (C.tensor N t.cod.2)) :
    t.run B P N ψ = u.run B P N ψ :=
  eqv.run_eq wellTyped ⟨dom_ψ, cod_ψ⟩

/-- The inclusion is a functor, into the positive morphisms: it preserves
composition, and the identity of `C` on an object is one for every term from
or to it. -/
theorem inclusion_functor (f g : C.Hom) (composable : C.cod f = C.dom g)
    (t : Term C) (X : C.Ob) :
    Eqv C (pos (C.comp f g)) (comp (pos f) (pos g))
    ∧ (t.dom = (X, C.unit) → Eqv C (comp (pos (C.id X)) t) t)
    ∧ (t.cod = (X, C.unit) → Eqv C (comp t (pos (C.id X))) t) :=
  ⟨.pos_comp f g composable, .pos_id_comp t X, .comp_pos_id t X⟩

/-- The inclusion preserves the feedback: that of `C` is the loop of a cap
and a cup around the morphism. -/
theorem inclusion_feedback (X Y M : C.Ob) (f : C.Hom)
    (dom_f : C.dom f = C.tensor X (C.delayOb M)) (cod_f : C.cod f = C.tensor Y M) :
    Eqv C (pos (C.feedback X Y M f))
      (comp (comp (whisk X C.unit (cap M)) (whisk C.unit M (pos f)))
        (whisk Y C.unit (cup M))) :=
  .loop_pos X Y M f dom_f cod_f

/-- The inclusion is faithful: two morphisms of `C` equal as positive
morphisms are equal. The equations collapse nothing of `C`. -/
theorem inclusion_faithful {f g : C.Hom} (eqv : Eqv C (pos f) (pos g)) : f = g :=
  eqv.faithful

/-- The inclusion is full: a well typed term between positive objects, with
any caps, cups and negative morphisms inside, is a morphism of `C` between
them. -/
theorem inclusion_full (t : Term C) (wellTyped : t.WellTyped) {X Y : C.Ob}
    (dom_t : t.dom = (X, C.unit)) (cod_t : t.cod = (Y, C.unit)) :
    ∃ f, C.dom f = X ∧ C.cod f = Y ∧ Eqv C t (pos f) :=
  ⟨t.toHom, (t.toHom_into wellTyped dom_t cod_t).1,
    (t.toHom_into wellTyped dom_t cod_t).2, t.full wellTyped dom_t cod_t⟩

end DisCoLean.Statements.Feedback
