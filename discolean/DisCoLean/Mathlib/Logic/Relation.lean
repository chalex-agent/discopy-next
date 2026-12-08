/-
Copyright (c) 2026 nightmare6728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: nightmare6728
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

/-!
# Newman's lemma

A locally confluent relation is confluent from every element it terminates
from, and so it joins every two elements of an equivalence class on which it
terminates. Termination is asked only where it is used, as `Acc` of the
converse, so that it can hold on some classes and fail on others.

A relation terminates from an element with finitely many reducts, none of
which lies on a cycle (`Relation.acc_of_finite_of_acyclic`).
-/

@[expose] public section

namespace Relation

variable {α : Type*} {r : α → α → Prop}

/-- Two steps from one element lead to a common element. -/
def LocallyConfluent (r : α → α → Prop) : Prop :=
  ∀ a b c, r a b → r a c → Join (ReflTransGen r) b c

/-- Newman's lemma, from one element: where `r` terminates, it is confluent. -/
theorem LocallyConfluent.join (hlc : LocallyConfluent r) {a : α}
    (ha : Acc (fun y x => r x y) a) {b c : α} (hb : ReflTransGen r a b)
    (hc : ReflTransGen r a c) : Join (ReflTransGen r) b c := by
  induction ha generalizing b c with
  | intro a _ ih =>
    rcases hb.cases_head with rfl | ⟨b1, hab1, hb1b⟩
    · exact ⟨c, hc, .refl⟩
    rcases hc.cases_head with rfl | ⟨c1, hac1, hc1c⟩
    · exact ⟨b, .refl, .head hab1 hb1b⟩
    obtain ⟨d1, hb1d1, hc1d1⟩ := hlc a b1 c1 hab1 hac1
    obtain ⟨e, hbe, hd1e⟩ := ih b1 hab1 hb1b hb1d1
    obtain ⟨f, hcf, hef⟩ := ih c1 hac1 hc1c (hc1d1.trans hd1e)
    exact ⟨f, hbe.trans hef, hcf⟩

/-- Church–Rosser on a class where `r` terminates: any two of its elements
have a common reduct. -/
theorem LocallyConfluent.join_of_eqvGen (hlc : LocallyConfluent r) {a : α}
    (hacc : ∀ x, EqvGen r a x → Acc (fun y x => r x y) x) {b c : α} (hb : EqvGen r a b)
    (h : EqvGen r b c) : Join (ReflTransGen r) b c := by
  induction h with
  | rel x y hxy => exact ⟨y, .single hxy, .refl⟩
  | refl => exact ⟨_, .refl, .refl⟩
  | symm x y hxy ih =>
    obtain ⟨d, hy, hx⟩ := ih (EqvGen.trans _ _ _ hb (EqvGen.symm _ _ hxy))
    exact ⟨d, hx, hy⟩
  | trans x y z hxy _ ih ih' =>
    obtain ⟨p, hxp, hyp⟩ := ih hb
    have hay := EqvGen.trans _ _ _ hb hxy
    obtain ⟨q, hyq, hzq⟩ := ih' hay
    obtain ⟨t, hpt, hqt⟩ := hlc.join (hacc y hay) hyp hyq
    exact ⟨t, hxp.trans hpt, hzq.trans hqt⟩

/-- A relation terminates from an element whose reducts are finitely many and
lie on no cycle: each step loses the element it starts from. -/
theorem acc_of_finite_of_acyclic {a : α} (hfin : {b | ReflTransGen r a b}.Finite)
    (hacyc : ∀ b, ReflTransGen r a b → ¬TransGen r b b) : Acc (fun y x => r x y) a := by
  suffices key : ∀ n (a : α), {b | ReflTransGen r a b}.ncard = n →
      {b | ReflTransGen r a b}.Finite → (∀ b, ReflTransGen r a b → ¬TransGen r b b) →
      Acc (fun y x => r x y) a from key _ a rfl hfin hacyc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn hfin hacyc
    refine ⟨a, fun b hab => ?_⟩
    have hsub : {c | ReflTransGen r b c} ⊂ {c | ReflTransGen r a c} := by
      refine ⟨fun c hc => .head hab hc, fun h => hacyc a .refl ?_⟩
      exact TransGen.head' hab (h (ReflTransGen.refl (a := a)))
    exact ih _ (hn ▸ Set.ncard_lt_ncard hsub hfin) b rfl (hfin.subset hsub.1)
      fun c hc => hacyc c (.head hab hc)

end Relation
