import DisCoLean.Monoidal.Staircase.Diagram
import Mathlib.Logic.Relation

/-!
# Interchange, the comparison of `monoidal.Diagram`

Diagram(S) is premonoidal on the nose: two diagrams are equal when they have
the same layers. They are equal as morphisms of the free monoidal category
when an interchanger rewrites one into the other, which is what
`monoidal.Diagram.interchange` does and `monoidal.InterchangeEquation` checks.

An `Interchanger` is two boxes side by side, `box0` on the left of `box1`,
with the wires `left`, `mid` and `right` around them: its `source` is `box0`
then `box1`, its `target` is `box1` then `box0`. A step of `interchanges`
replaces one with the other at two adjacent layers, and `rewrites` computes
every step from a list of layers. Two diagrams are `InterchangeEquation` when
they have the same domain and a sequence of steps leads from the layers of
one to those of the other.

Proved: a step keeps the domain and the codomain, `rewrites` finds exactly the
steps, the relation is an equivalence and a congruence for composition and
whiskering, and the interchange law holds up to it for any two diagrams.
-/

namespace DisCoLean.Monoidal.Staircase

variable {S : Signature}

instance [DecidableEq S.Ob] [DecidableEq S.Box] : DecidableEq (Layer S) :=
  fun a b =>
    if h : a.left = b.left ∧ a.box = b.box ∧ a.right = b.right then
      isTrue (by
        cases a; cases b; dsimp only at h
        obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    else isFalse (by rintro rfl; exact h ⟨rfl, rfl, rfl⟩)

/-- Two boxes side by side, `box0` on the left of `box1`. -/
structure Interchanger (S : Signature) where
  left : List S.Ob
  box0 : S.Box
  mid : List S.Ob
  box1 : S.Box
  right : List S.Ob

namespace Interchanger

  /-- `box0` first, then `box1`. -/
  def source (I : Interchanger S) : List (Layer S) :=
    [⟨I.left, I.box0, I.mid ++ S.dom I.box1 ++ I.right⟩,
     ⟨I.left ++ S.cod I.box0 ++ I.mid, I.box1, I.right⟩]

  /-- `box1` first, then `box0`. -/
  def target (I : Interchanger S) : List (Layer S) :=
    [⟨I.left ++ S.dom I.box0 ++ I.mid, I.box1, I.right⟩,
     ⟨I.left, I.box0, I.mid ++ S.cod I.box1 ++ I.right⟩]

  def dom (I : Interchanger S) : List S.Ob :=
    I.left ++ S.dom I.box0 ++ I.mid ++ S.dom I.box1 ++ I.right

  def cod (I : Interchanger S) : List S.Ob :=
    I.left ++ S.cod I.box0 ++ I.mid ++ S.cod I.box1 ++ I.right

  theorem composable_source (I : Interchanger S) (X : List S.Ob)
      (below : List (Layer S)) :
      Composable X (I.source ++ below) ↔ X = I.dom ∧ Composable I.cod below := by
    simp [Composable, source, dom, cod, Layer.dom, Layer.cod, eq_comm]

  theorem composable_target (I : Interchanger S) (X : List S.Ob)
      (below : List (Layer S)) :
      Composable X (I.target ++ below) ↔ X = I.dom ∧ Composable I.cod below := by
    simp [Composable, target, dom, cod, Layer.dom, Layer.cod, eq_comm]

  theorem codFrom_source (I : Interchanger S) (X : List S.Ob)
      (below : List (Layer S)) :
      codFrom X (I.source ++ below) = codFrom I.cod below := by
    simp [codFrom, source, cod, Layer.cod]

  theorem codFrom_target (I : Interchanger S) (X : List S.Ob)
      (below : List (Layer S)) :
      codFrom X (I.target ++ below) = codFrom I.cod below := by
    simp [codFrom, target, cod, Layer.cod]

  /-- The interchanger with `Z` on its left. -/
  def whiskerLeft (Z : List S.Ob) (I : Interchanger S) : Interchanger S :=
    { I with left := Z ++ I.left }

  /-- The interchanger with `Z` on its right. -/
  def whiskerRight (I : Interchanger S) (Z : List S.Ob) : Interchanger S :=
    { I with right := I.right ++ Z }

  theorem source_whiskerLeft (Z : List S.Ob) (I : Interchanger S) :
      (I.whiskerLeft Z).source = I.source.map (Layer.whiskerLeft Z) := by
    simp [whiskerLeft, source, Layer.whiskerLeft]

  theorem target_whiskerLeft (Z : List S.Ob) (I : Interchanger S) :
      (I.whiskerLeft Z).target = I.target.map (Layer.whiskerLeft Z) := by
    simp [whiskerLeft, target, Layer.whiskerLeft]

  theorem source_whiskerRight (I : Interchanger S) (Z : List S.Ob) :
      (I.whiskerRight Z).source = I.source.map (Layer.whiskerRight · Z) := by
    simp [whiskerRight, source, Layer.whiskerRight]

  theorem target_whiskerRight (I : Interchanger S) (Z : List S.Ob) :
      (I.whiskerRight Z).target = I.target.map (Layer.whiskerRight · Z) := by
    simp [whiskerRight, target, Layer.whiskerRight]

  variable [DecidableEq S.Ob] [DecidableEq S.Box]

  /-- The interchanger whose source is the two layers, if there is one: `mid`
  is what the second layer has on its left beyond the first box. -/
  def ofSource (l0 l1 : Layer S) : Option (Interchanger S) :=
    let I : Interchanger S :=
      ⟨l0.left, l0.box, l1.left.drop (l0.left.length + (S.cod l0.box).length),
        l1.box, l1.right⟩
    if I.source = [l0, l1] then some I else none

  /-- The interchanger whose target is the two layers, if there is one. -/
  def ofTarget (l0 l1 : Layer S) : Option (Interchanger S) :=
    let I : Interchanger S :=
      ⟨l1.left, l1.box, l0.left.drop (l1.left.length + (S.dom l1.box).length),
        l0.box, l0.right⟩
    if I.target = [l0, l1] then some I else none

  theorem ofSource_eq_some {l0 l1 : Layer S} {I : Interchanger S} :
      ofSource l0 l1 = some I ↔ I.source = [l0, l1] := by
    constructor
    · intro h
      dsimp only [ofSource] at h
      split at h
      · cases h; assumption
      · cases h
    · intro h
      simp only [source, List.cons.injEq, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [ofSource, source]

  theorem ofTarget_eq_some {l0 l1 : Layer S} {I : Interchanger S} :
      ofTarget l0 l1 = some I ↔ I.target = [l0, l1] := by
    constructor
    · intro h
      dsimp only [ofTarget] at h
      split at h
      · cases h; assumption
      · cases h
    · intro h
      simp only [target, List.cons.injEq, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [ofTarget, target]

end Interchanger

/-- One interchanger, either way, at two adjacent layers. -/
inductive InterchangeStep : List (Layer S) → List (Layer S) → Prop
  | source (I : Interchanger S) (below : List (Layer S)) :
      InterchangeStep (I.source ++ below) (I.target ++ below)
  | target (I : Interchanger S) (below : List (Layer S)) :
      InterchangeStep (I.target ++ below) (I.source ++ below)
  | cons (l : Layer S) {ls ms : List (Layer S)} :
      InterchangeStep ls ms → InterchangeStep (l :: ls) (l :: ms)

namespace InterchangeStep

  theorem symm {ls ms : List (Layer S)} (h : InterchangeStep ls ms) :
      InterchangeStep ms ls := by
    induction h with
    | source I below => exact target I below
    | target I below => exact source I below
    | cons l _ ih => exact cons l ih

  theorem composable_iff {ls ms : List (Layer S)} (h : InterchangeStep ls ms)
      (X : List S.Ob) : Composable X ls ↔ Composable X ms := by
    induction h generalizing X with
    | source I below => rw [I.composable_source, I.composable_target]
    | target I below => rw [I.composable_source, I.composable_target]
    | cons l _ ih => simp only [Composable, ih]

  theorem codFrom_eq {ls ms : List (Layer S)} (h : InterchangeStep ls ms)
      (X : List S.Ob) : codFrom X ls = codFrom X ms := by
    induction h generalizing X with
    | source I below => rw [I.codFrom_source, I.codFrom_target]
    | target I below => rw [I.codFrom_source, I.codFrom_target]
    | cons l _ ih => exact ih l.cod

  theorem append_left (above : List (Layer S)) {ls ms : List (Layer S)}
      (h : InterchangeStep ls ms) : InterchangeStep (above ++ ls) (above ++ ms) := by
    induction above with
    | nil => exact h
    | cons l above ih => exact cons l ih

  theorem append_right {ls ms : List (Layer S)} (h : InterchangeStep ls ms)
      (below : List (Layer S)) : InterchangeStep (ls ++ below) (ms ++ below) := by
    induction h with
    | source I rest => simpa using source I (rest ++ below)
    | target I rest => simpa using target I (rest ++ below)
    | cons l _ ih => exact cons l ih

  theorem map_whiskerLeft (Z : List S.Ob) {ls ms : List (Layer S)}
      (h : InterchangeStep ls ms) :
      InterchangeStep (ls.map (Layer.whiskerLeft Z)) (ms.map (Layer.whiskerLeft Z)) := by
    induction h with
    | source I below =>
      simpa [← I.source_whiskerLeft, ← I.target_whiskerLeft]
        using source (I.whiskerLeft Z) (below.map (Layer.whiskerLeft Z))
    | target I below =>
      simpa [← I.source_whiskerLeft, ← I.target_whiskerLeft]
        using target (I.whiskerLeft Z) (below.map (Layer.whiskerLeft Z))
    | cons l _ ih => exact cons _ ih

  theorem map_whiskerRight (Z : List S.Ob) {ls ms : List (Layer S)}
      (h : InterchangeStep ls ms) :
      InterchangeStep (ls.map (Layer.whiskerRight · Z))
        (ms.map (Layer.whiskerRight · Z)) := by
    induction h with
    | source I below =>
      simpa [← I.source_whiskerRight, ← I.target_whiskerRight]
        using source (I.whiskerRight Z) (below.map (Layer.whiskerRight · Z))
    | target I below =>
      simpa [← I.source_whiskerRight, ← I.target_whiskerRight]
        using target (I.whiskerRight Z) (below.map (Layer.whiskerRight · Z))
    | cons l _ ih => exact cons _ ih

end InterchangeStep

section Rewrites

variable [DecidableEq S.Ob] [DecidableEq S.Box]

/-- Every list of layers one interchanger away, from the top down, each pair
of adjacent layers read as a source, then as a target. -/
def rewrites : List (Layer S) → List (List (Layer S))
  | l0 :: l1 :: ls =>
    ((Interchanger.ofSource l0 l1).toList.map (·.target ++ ls)
      ++ (Interchanger.ofTarget l0 l1).toList.map (·.source ++ ls))
      ++ (rewrites (l1 :: ls)).map (l0 :: ·)
  | _ => []

theorem mem_rewrites {ls ms : List (Layer S)} :
    ms ∈ rewrites ls ↔ InterchangeStep ls ms := by
  constructor
  · intro h
    induction ls using rewrites.induct generalizing ms with
    | case1 l0 l1 ls ih =>
      simp only [rewrites, List.mem_append, List.mem_map, Option.mem_toList] at h
      rcases h with (⟨I, hI, rfl⟩ | ⟨I, hI, rfl⟩) | ⟨ms, hms, rfl⟩
      · have e := Interchanger.ofSource_eq_some.1 hI
        have := InterchangeStep.source I ls
        rwa [e] at this
      · have e := Interchanger.ofTarget_eq_some.1 hI
        have := InterchangeStep.target I ls
        rwa [e] at this
      · exact .cons l0 (ih hms)
    | case2 ls h' => cases ls with
      | nil => simp [rewrites] at h
      | cons l ls => cases ls with
        | nil => simp [rewrites] at h
        | cons l' ls => exact absurd rfl (h' l l' ls)
  · intro h
    induction h with
    | source I below =>
      simp only [Interchanger.source, List.cons_append, List.nil_append, rewrites]
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rw [(Interchanger.ofSource_eq_some (I := I)).2 rfl]
      simp [Interchanger.target]
    | target I below =>
      simp only [Interchanger.target, List.cons_append, List.nil_append, rewrites]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [(Interchanger.ofTarget_eq_some (I := I)).2 rfl]
      simp [Interchanger.source]
    | @cons l ls ms _ ih =>
      match ls, ih with
      | l1 :: ls, ih =>
        simp only [rewrites]
        exact List.mem_append_right _ (List.mem_map_of_mem ih)

end Rewrites

/-- Two lists of layers are interchangeable when a sequence of steps leads
from one to the other. -/
def InterchangeEquation (ls ms : List (Layer S)) : Prop :=
  Relation.ReflTransGen InterchangeStep ls ms

namespace InterchangeEquation

  theorem refl (ls : List (Layer S)) : InterchangeEquation ls ls :=
    Relation.ReflTransGen.refl

  theorem symm {ls ms : List (Layer S)} (h : InterchangeEquation ls ms) :
      InterchangeEquation ms ls :=
    by
    induction h with
    | refl => exact refl _
    | tail _ step ih => exact (Relation.ReflTransGen.single step.symm).trans ih

  theorem trans {ls ms ns : List (Layer S)} (h : InterchangeEquation ls ms)
      (h' : InterchangeEquation ms ns) : InterchangeEquation ls ns :=
    Relation.ReflTransGen.trans h h'

  /-- A map of lists that sends steps to steps sends interchangeable lists to
  interchangeable lists. -/
  theorem map {f : List (Layer S) → List (Layer S)}
      (hf : ∀ {ls ms}, InterchangeStep ls ms → InterchangeStep (f ls) (f ms))
      {ls ms : List (Layer S)} (h : InterchangeEquation ls ms) :
      InterchangeEquation (f ls) (f ms) := by
    induction h with
    | refl => exact refl _
    | tail _ step ih => exact ih.tail (hf step)

  theorem equivalence : Equivalence (@InterchangeEquation S) :=
    ⟨refl, symm, trans⟩

  theorem composable_iff {ls ms : List (Layer S)} (h : InterchangeEquation ls ms)
      (X : List S.Ob) : Composable X ls ↔ Composable X ms := by
    induction h with
    | refl => rfl
    | tail _ step ih => exact ih.trans (step.composable_iff X)

  theorem codFrom_eq {ls ms : List (Layer S)} (h : InterchangeEquation ls ms)
      (X : List S.Ob) : codFrom X ls = codFrom X ms := by
    induction h with
    | refl => rfl
    | tail _ step ih => exact ih.trans (step.codFrom_eq X)

  theorem append {ls ms ls' ms' : List (Layer S)} (h : InterchangeEquation ls ms)
      (h' : InterchangeEquation ls' ms') : InterchangeEquation (ls ++ ls') (ms ++ ms') :=
    (map (f := (· ++ ls')) (fun s => s.append_right ls') h).trans
      (map (f := (ms ++ ·)) (fun s => s.append_left ms) h')

  theorem cons (l : Layer S) {ls ms : List (Layer S)} (h : InterchangeEquation ls ms) :
      InterchangeEquation (l :: ls) (l :: ms) :=
    append (ls := [l]) (refl _) h

  theorem map_whiskerLeft (Z : List S.Ob) {ls ms : List (Layer S)}
      (h : InterchangeEquation ls ms) :
      InterchangeEquation (ls.map (Layer.whiskerLeft Z)) (ms.map (Layer.whiskerLeft Z)) :=
    map (fun s => s.map_whiskerLeft Z) h

  theorem map_whiskerRight (Z : List S.Ob) {ls ms : List (Layer S)}
      (h : InterchangeEquation ls ms) :
      InterchangeEquation (ls.map (Layer.whiskerRight · Z))
        (ms.map (Layer.whiskerRight · Z)) :=
    map (fun s => s.map_whiskerRight Z) h

  /-- One layer slides down past a composable list of layers on its right. -/
  theorem slide (l : Layer S) {Y : List S.Ob} {ms : List (Layer S)}
      (h : Composable Y ms) :
      InterchangeEquation (Layer.whiskerRight l Y :: ms.map (Layer.whiskerLeft l.cod))
        (ms.map (Layer.whiskerLeft l.dom) ++ [Layer.whiskerRight l (codFrom Y ms)]) := by
    induction ms generalizing Y with
    | nil => exact refl _
    | cons m ms ih =>
      obtain ⟨rfl, h⟩ := h
      let I : Interchanger S := ⟨l.left, l.box, l.right ++ m.left, m.box, m.right⟩
      have step : InterchangeStep
          (Layer.whiskerRight l m.dom :: Layer.whiskerLeft l.cod m
            :: ms.map (Layer.whiskerLeft l.cod))
          (Layer.whiskerLeft l.dom m :: Layer.whiskerRight l m.cod
            :: ms.map (Layer.whiskerLeft l.cod)) := by
        have := InterchangeStep.source I (ms.map (Layer.whiskerLeft l.cod))
        simpa [I, Interchanger.source, Interchanger.target, Layer.whiskerLeft,
          Layer.whiskerRight, Layer.dom, Layer.cod] using this
      exact (Relation.ReflTransGen.single step).trans (cons _ (ih h))

  /-- A composable list of layers slides down past another on its right. -/
  theorem slides {X Y : List S.Ob} {ls ms : List (Layer S)}
      (hl : Composable X ls) (hm : Composable Y ms) :
      InterchangeEquation
        (ls.map (Layer.whiskerRight · Y) ++ ms.map (Layer.whiskerLeft (codFrom X ls)))
        (ms.map (Layer.whiskerLeft X) ++ ls.map (Layer.whiskerRight · (codFrom Y ms))) := by
    induction ls generalizing X with
    | nil => simpa [codFrom] using refl (ms.map (Layer.whiskerLeft X))
    | cons l ls ih =>
      obtain ⟨rfl, hl⟩ := hl
      have := (cons (Layer.whiskerRight l Y) (ih hl)).trans
        (append (slide l hm) (refl (ls.map (Layer.whiskerRight · (codFrom Y ms)))))
      simpa [codFrom] using this

end InterchangeEquation

namespace Diagram

  /-- Two diagrams are equal up to interchange: they have the same domain and
  interchangeable layers. -/
  def InterchangeEquation (f g : Diagram S) : Prop :=
    f.dom = g.dom ∧ Staircase.InterchangeEquation f.inside g.inside

  namespace InterchangeEquation

    theorem refl (f : Diagram S) : InterchangeEquation f f := ⟨rfl, .refl _⟩

    theorem symm {f g : Diagram S} (h : InterchangeEquation f g) : InterchangeEquation g f :=
      ⟨h.1.symm, h.2.symm⟩

    theorem trans {f g k : Diagram S} (h : InterchangeEquation f g)
        (h' : InterchangeEquation g k) : InterchangeEquation f k :=
      ⟨h.1.trans h'.1, h.2.trans h'.2⟩

    theorem equivalence : Equivalence (@InterchangeEquation S) := ⟨refl, symm, trans⟩

    theorem cod_eq {f g : Diagram S} (h : InterchangeEquation f g) : f.cod = g.cod := by
      simp only [cod, h.1]; exact h.2.codFrom_eq g.dom

    theorem whiskerLeft (Z : List S.Ob) {f g : Diagram S} (h : InterchangeEquation f g) :
        InterchangeEquation (Diagram.whiskerLeft Z f) (Diagram.whiskerLeft Z g) :=
      ⟨by simp [h.1], by simpa using h.2.map_whiskerLeft Z⟩

    theorem whiskerRight {f g : Diagram S} (h : InterchangeEquation f g) (Z : List S.Ob) :
        InterchangeEquation (Diagram.whiskerRight f Z) (Diagram.whiskerRight g Z) :=
      ⟨by simp [h.1], by simpa using h.2.map_whiskerRight Z⟩

    variable [DecidableEq S.Ob]

    theorem comp {f f' g g' : Diagram S} (hf : InterchangeEquation f f')
        (hg : InterchangeEquation g g') (h : f.cod = g.dom) :
        InterchangeEquation (Diagram.comp f g) (Diagram.comp f' g') := by
      have h' : f'.cod = g'.dom := hf.cod_eq.symm.trans (h.trans hg.1)
      refine ⟨by rw [dom_comp h, dom_comp h', hf.1], ?_⟩
      rw [inside_comp h, inside_comp h']
      exact hf.2.append hg.2

  end InterchangeEquation

  /-- The interchange law, up to interchange: `f ⊗ g`, which is `f` then `g`,
  is `g` then `f`. -/
  theorem interchange [DecidableEq S.Ob] (f g : Diagram S) :
      InterchangeEquation (tensor f g)
        (comp (whiskerLeft f.dom g) (whiskerRight f g.cod)) := by
    have left : (whiskerRight f g.dom).cod = (whiskerLeft f.cod g).dom := by
      rw [cod_whiskerRight]; rfl
    have right : (whiskerLeft f.dom g).cod = (whiskerRight f g.cod).dom := by
      rw [cod_whiskerLeft]; rfl
    show InterchangeEquation (comp (whiskerRight f g.dom) (whiskerLeft f.cod g)) _
    refine ⟨by rw [dom_comp left, dom_comp right]; rfl, ?_⟩
    rw [inside_comp left, inside_comp right, inside_whiskerRight, inside_whiskerLeft,
      inside_whiskerLeft, inside_whiskerRight]
    exact Staircase.InterchangeEquation.slides f.composable g.composable

  variable [DecidableEq S.Ob] [DecidableEq S.Box]

  /-- Every diagram one interchanger away, as `InterchangeEquation.swaps`
  gives them for every layer. -/
  def interchanges (f : Diagram S) : List (Diagram S) :=
    (rewrites f.inside).attach.map fun ms =>
      ofLayers f.dom ms.1 (((mem_rewrites.1 ms.2).composable_iff f.dom).1 f.composable)

  theorem mem_interchanges {f g : Diagram S} :
      g ∈ f.interchanges ↔ f.dom = g.dom ∧ InterchangeStep f.inside g.inside := by
    constructor
    · intro h
      obtain ⟨⟨ms, hms⟩, _, rfl⟩ := List.mem_map.1 h
      exact ⟨rfl, by simpa using mem_rewrites.1 hms⟩
    · rintro ⟨hdom, hstep⟩
      refine List.mem_map.2 ⟨⟨g.inside, mem_rewrites.2 hstep⟩, List.mem_attach _ _, ?_⟩
      exact ext (by simp [hdom]) (by simp)

  /-- Up to interchange is reachable by `interchanges`. -/
  theorem interchangeable_iff {f g : Diagram S} :
      InterchangeEquation f g ↔ Relation.ReflTransGen (fun f g => g ∈ interchanges f) f g := by
    constructor
    · rintro ⟨hdom, h⟩
      have hc : Composable f.dom g.inside := by rw [hdom]; exact g.composable
      rw [← show ofLayers f.dom g.inside hc = g from ext hdom (inside_ofLayers hc)]
      revert hc
      generalize g.inside = ms at h
      induction h with
      | refl => intro hc; rw [show ofLayers f.dom f.inside hc = f from ofLayers_self f]
      | @tail ns ms _ step ih =>
        intro hm
        exact (ih ((step.composable_iff f.dom).2 hm)).tail
          (mem_interchanges.2 ⟨rfl, by simpa using step⟩)
    · intro h
      induction h with
      | refl => exact InterchangeEquation.refl _
      | tail _ step ih =>
        obtain ⟨hdom, hstep⟩ := mem_interchanges.1 step
        exact ih.trans ⟨hdom, .single hstep⟩

end Diagram

end DisCoLean.Monoidal.Staircase
