import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.BigOperators.Group.List.Basic
import DisCoLean.Monoidal.Model
import DisCoLean.Mathlib.Logic.Relation

/-!
# Normalisation up to interchange

`orbit` is `InterchangeEquation.orbit`: breadth first from the staircases of
a diagram, every diagram its `steps` reach. It decides the chosen relation.
`normalize` is `Diagram.normalize`: passes of right (or left) interchangers
over a staircase. Python's `normal_form` raises when a step repeats, e.g.
two scalars swapping forever; here that domain is the precondition
`normalisable`, and the repeat is detected by equality, which Python's
faithful `str` stands for. Both loops run on fuel, a bound on the size of
the orbit, which suffices when the plumbing is discrete: the orbit is
closed (`orbit_closed`) and `normalize` ends where no right interchanger
applies (`lastReduct_irreducible`). The normal form is complete on
boundary-connected diagrams (`lastReduct_eq_of_equiv`), where right
interchangers terminate; two scalars, which cycle, are not. Locations, and so `place`, are not
modelled.
-/

namespace DisCoLean.Monoidal.Diagram

  variable {S : Signature} {P : Plumbing S} [DecidableEq S.Ob] [DecidableEq S.Box]

  /-- The number of boxes_and_offsets, i.e. of layers of the staircases. -/
  def itemCount (f : Diagram P) : Nat := (f.inside.map (·.boxes_and_offsets.length)).sum

  /-- An orbit is at most the orders of the boxes_and_offsets times their offsets. -/
  def orbitBound (f : Diagram P) : Nat :=
    let width := f.dom.length + (f.inside.map fun l => l.dom.length + l.cod.length).sum
    (itemCount f).factorial * (width + 1) ^ itemCount f

  /-- `ys` after `r`, in order, each unless it is there already, as
  `InterchangeEquation.orbit` appends each new swap. -/
  def addNew (r ys : List (Diagram P)) : List (Diagram P) :=
    ys.foldl (fun r y => if y ∈ r then r else r ++ [y]) r

  /-- `InterchangeEquation.orbit`, from the staircases of a diagram. -/
  def orbit (f : Diagram P) : List (Diagram P) := go (orbitBound f.staircase) [f.staircase] 0
  where
    go : Nat → List (Diagram P) → Nat → List (Diagram P)
      | 0, result, _ => result
      | fuel + 1, result, position => match result[position]? with
        | none => result
        | some current => go fuel (addNew result (steps current)) (position + 1)

  theorem addNew_spec : ∀ (r ys : List (Diagram P)), ∃ new, addNew r ys = r ++ new ∧
      (∀ x ∈ new, x ∈ ys) ∧ (∀ y ∈ ys, y ∈ addNew r ys) ∧ (r.Nodup → (addNew r ys).Nodup)
    | r, [] => ⟨[], by simp [addNew]⟩
    | r, y :: ys => by
      have hstep : addNew r (y :: ys) = addNew (if y ∈ r then r else r ++ [y]) ys := rfl
      obtain ⟨new, hnew, hsub, hall, hnd⟩ := addNew_spec (if y ∈ r then r else r ++ [y]) ys
      rw [hstep]
      by_cases hy : y ∈ r
      · simp only [hy, ite_true] at hnew hall hnd ⊢
        refine ⟨new, hnew, fun x hx => List.mem_cons_of_mem _ (hsub x hx), ?_, hnd⟩
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · rw [hnew]; exact List.mem_append_left _ hy
        · exact hall z hz
      · simp only [hy, ite_false] at hnew hall hnd ⊢
        refine ⟨y :: new, by simp [hnew], ?_, ?_, fun h => hnd (by
          rw [List.nodup_append]
          exact ⟨h, by simp, fun x hx z hz => by
            rw [List.mem_singleton] at hz; subst hz; exact fun e => hy (e ▸ hx)⟩)⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub x hx)
        · intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · rw [hnew]; simp
          · exact hall z hz

  theorem orbit_go_mem {x : Diagram P} :
      ∀ (fuel : Nat) (result : List (Diagram P)) (position : Nat),
      x ∈ result → x ∈ orbit.go fuel result position
    | 0, _, _, h => by simpa [orbit.go] using h
    | fuel + 1, result, position, h => by
      simp only [orbit.go]
      split
      · exact h
      · rename_i current _
        obtain ⟨new, hnew, -⟩ := addNew_spec result (steps current)
        exact orbit_go_mem fuel _ _ (hnew ▸ List.mem_append_left _ h)

  /-- Each diagram the search adds is a step from one it has. -/
  theorem orbit_go_equiv {f : Diagram P} :
      ∀ (fuel : Nat) (result : List (Diagram P)) (position : Nat),
      (∀ x ∈ result, f ≈ x) → ∀ x ∈ orbit.go fuel result position, f ≈ x
    | 0, _, _, h => by simpa [orbit.go] using h
    | fuel + 1, result, position, h => by
      simp only [orbit.go]
      split
      · exact h
      · rename_i current hcurrent
        obtain ⟨new, hnew, hsub, -⟩ := addNew_spec result (steps current)
        refine orbit_go_equiv fuel _ _ fun x hx => ?_
        rw [hnew] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h x hx
        · exact Setoid.trans (h _ (List.mem_of_getElem? hcurrent))
            (show current ≈ x from Relation.EqvGen.rel _ _ (hsub x hx))

  theorem orbit_equiv {f x : Diagram P} (h : x ∈ orbit f) : f ≈ x :=
    orbit_go_equiv _ _ _ (fun y hy => by
      rw [List.mem_singleton.1 hy]; exact equiv_staircase f) x h

  /-! The fuel suffices. The orbit of a staircase `s` lies among the staircases
  from `s.dom` whose boxes_and_offsets are those of `s` in some order, each at an offset of
  at most the width of `s`. With discrete plumbing a staircase is determined by
  its boxes_and_offsets, so there are at most `orbitBound s` of them, and the search, which
  visits a new diagram at each turn, closes before its fuel runs out. -/


  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  theorem items_of_isStaircase {g : Diagram P} (h : g.isStaircase = true) :
      ∀ l ∈ g.inside, ∃ i, l.boxes_and_offsets = [i] := by
    intro l hl
    simp only [isStaircase, List.all_eq_true, beq_iff_eq] at h
    exact List.length_eq_one_iff.1 (h l hl)

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  /-- Layers of one item each are the decoding of their boxes_and_offsets. -/
  theorem go_flatMap_items [P.Discrete] : ∀ {X : Ty S} {ls : List (Layer P)},
      Cat.Composable (Layer.graph P) X ls → (∀ l ∈ ls, ∃ i, l.boxes_and_offsets = [i]) →
      decode?.go X (ls.flatMap Layer.boxes_and_offsets) = some ls
    | _, [], _, _ => rfl
    | X, l :: ls, ⟨hX, h⟩, hi => by
      obtain ⟨⟨c, o⟩, hl⟩ := hi l (by simp)
      have hX : l.dom = X := hX
      subst hX
      rw [List.flatMap_cons, hl]
      simp only [List.singleton_append, decode?.go, Layer.decode_layer?_self hl, Option.bind_eq_bind,
        Option.bind_some, go_flatMap_items h (fun m hm => hi m (by simp [hm])), Option.pure_def]

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  /-- With discrete plumbing, a staircase is its domain and its boxes_and_offsets. -/
  theorem eq_of_itemList [P.Discrete] {y z : Diagram P} (hy : y.isStaircase = true)
      (hz : z.isStaircase = true) (hd : y.dom = z.dom) (hi : y.itemList = z.itemList) : y = z := by
    have h1 := go_flatMap_items y.composable (items_of_isStaircase hy)
    have h2 := go_flatMap_items z.composable (items_of_isStaircase hz)
    change decode?.go y.dom y.itemList = _ at h1
    change decode?.go z.dom z.itemList = _ at h2
    rw [hd, hi, h2] at h1
    exact Cat.Arrow.ext hd (Option.some.inj h1).symm

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  /-- An offset is at most the domain and every codomain before it. -/
  theorem offset_le : ∀ {X : Ty S} {ls : List (Layer P)},
      Cat.Composable (Layer.graph P) X ls → (∀ l ∈ ls, ∃ i, l.boxes_and_offsets = [i]) →
      ∀ i ∈ ls.flatMap Layer.boxes_and_offsets,
        i.2 ≤ X.length + ((ls.flatMap Layer.boxes_and_offsets).map (·.1.cod.length)).sum
    | _, [], _, _, i, hi => by simp at hi
    | X, l :: ls, ⟨hX, h⟩, hs, i, hi => by
      obtain ⟨⟨c, o⟩, hl⟩ := hs l (by simp)
      have hX : l.dom = X := hX
      subst hX
      obtain ⟨A, B, hd, hc, hA⟩ := Layer.boundary_of_items hl
      have ih := offset_le h (fun m hm => hs m (by simp [hm]))
      have hdl : l.dom.length = A.length + c.dom.length + B.length := by
        simp only [Ty.length, hd, List.length_append]
      have hcl : l.cod.length = A.length + c.cod.length + B.length := by
        simp only [Ty.length, hc, List.length_append]
      rw [List.flatMap_cons, hl] at hi ⊢
      simp only [List.singleton_append, List.map_cons, List.sum_cons] at hi ⊢
      rcases List.mem_cons.1 hi with rfl | hi
      · simp only; omega
      · have := ih i hi
        change i.2 ≤ l.cod.length + _ at this
        omega

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  /-- The codomains of the boxes_and_offsets fit in those of their layers. -/
  theorem sum_cod_le : ∀ {ls : List (Layer P)}, (∀ l ∈ ls, ∃ i, l.boxes_and_offsets = [i]) →
      ((ls.flatMap Layer.boxes_and_offsets).map (·.1.cod.length)).sum ≤
        (ls.map fun l => l.dom.length + l.cod.length).sum
    | [], _ => by simp
    | l :: ls, hs => by
      obtain ⟨⟨c, o⟩, hl⟩ := hs l (by simp)
      obtain ⟨A, B, -, hc, -⟩ := Layer.boundary_of_items hl
      have := sum_cod_le (ls := ls) (fun m hm => hs m (by simp [hm]))
      have hcl : l.cod.length = A.length + c.cod.length + B.length := by
        simp only [Ty.length, hc, List.length_append]
      rw [List.flatMap_cons, hl]
      simp only [List.singleton_append, List.map_cons, List.sum_cons]
      omega

  omit [DecidableEq S.Box] in
  /-- A step of a staircase reorders its boxes_and_offsets. -/
  theorem itemList_perm_of_steps [P.Discrete] {x y : Diagram P} (hx : x.isStaircase = true)
      (h : y ∈ steps x) : (y.itemList.map (·.1)).Perm (x.itemList.map (·.1)) := by
    have hy := steps_isStaircase h
    unfold steps at h
    rw [ite_eq_left hx] at h
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
    obtain ⟨k, -, left, -, hg'⟩ := h
    obtain ⟨l0, l1, m0, m1, c0, c1, off0, off1, o0, o1, hfin, hgin, -, -, h0, h1, hi0, hi1, -⟩ :=
      swapAt?_discrete hy hg'
    simp only [itemList]
    rw [hgin]
    conv_rhs => rw [hfin]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, h0, h1, hi0, hi1,
      List.map_append, List.map_cons, List.map_nil, List.append_nil, List.singleton_append]
    exact List.Perm.append_right _ (List.Perm.append_left _ (List.Perm.swap _ _ []))

  /-- Every list of `n` offsets of at most `W`. -/
  def offsetLists : Nat → Nat → List (List Nat)
    | 0, _ => [[]]
    | n + 1, W => (List.range (W + 1)).flatMap fun o => (offsetLists n W).map (o :: ·)

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  theorem length_offsetLists : ∀ n W, (offsetLists n W).length = (W + 1) ^ n
    | 0, _ => rfl
    | n + 1, W => by
      simp [offsetLists, List.length_flatMap, length_offsetLists n W, pow_succ, mul_comm]

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  theorem mem_offsetLists : ∀ {n W : Nat} {os : List Nat}, os.length = n → (∀ o ∈ os, o ≤ W) →
      os ∈ offsetLists n W
    | 0, _, [], _, _ => by simp [offsetLists]
    | 0, _, _ :: _, hl, _ => by simp at hl
    | _ + 1, _, [], hl, _ => by simp at hl
    | n + 1, W, o :: os, hl, h => by
      simp only [offsetLists, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨o, by have := h o (by simp); omega, os,
        mem_offsetLists (by simpa using hl) (fun p hp => h p (by simp [hp])), rfl⟩

  /-- Every list of boxes_and_offsets: the components of `L` in some order, at offsets of
  at most `W`. -/
  def candidates (L : List (Layer.Component P)) (W : Nat) :
      List (List (Layer.Component P × Nat)) :=
    L.permutations.flatMap fun cs => (offsetLists cs.length W).map (cs.zip ·)

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  theorem length_candidates (L : List (Layer.Component P)) (W : Nat) :
      (candidates L W).length = L.length.factorial * (W + 1) ^ L.length := by
    simp only [candidates, List.length_flatMap, List.length_map, length_offsetLists]
    rw [List.map_congr_left (g := fun _ => (W + 1) ^ L.length)
      (fun cs hcs => by rw [(List.mem_permutations.1 hcs).length_eq])]
    simp [List.length_permutations]

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  theorem mem_candidates {L : List (Layer.Component P)} {W : Nat}
      {I : List (Layer.Component P × Nat)} (hp : (I.map (·.1)).Perm L) (hW : ∀ i ∈ I, i.2 ≤ W) :
      I ∈ candidates L W := by
    simp only [candidates, List.mem_flatMap, List.mem_map]
    refine ⟨I.map (·.1), List.mem_permutations.2 hp, I.map (·.2),
      mem_offsetLists (by simp) (fun o ho => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
        exact hW i hi), ?_⟩
    rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]

  /-- A breadth-first search that visits a new diagram at each turn, among at
  most `B` diagrams, closes within `B` turns. -/
  theorem orbit_go_closed (good : Diagram P → Prop) (B : Nat)
      (hsteps : ∀ x, good x → ∀ y ∈ steps x, good y)
      (hcount : ∀ r : List (Diagram P), r.Nodup → (∀ x ∈ r, good x) → r.length ≤ B) :
      ∀ (fuel : Nat) (result : List (Diagram P)) (position : Nat),
      result.Nodup → (∀ x ∈ result, good x) → position ≤ result.length → B ≤ fuel + position →
      (∀ x ∈ result.take position, ∀ y ∈ steps x, y ∈ result) →
      ∀ x ∈ orbit.go fuel result position, ∀ y ∈ steps x, y ∈ orbit.go fuel result position
    | 0, result, position, hnd, hgood, _, hB, hdone, x, hx, y, hy => by
      simp only [orbit.go] at hx ⊢
      have := hcount result hnd hgood
      exact hdone x (by rw [List.take_of_length_le (by omega)]; exact hx) y hy
    | fuel + 1, result, position, hnd, hgood, hpos, hB, hdone, x, hx, y, hy => by
      simp only [orbit.go] at hx ⊢
      cases hc : result[position]? with
      | none =>
        simp only [hc] at hx ⊢
        have := List.getElem?_eq_none_iff.1 hc
        exact hdone x (by rw [List.take_of_length_le this]; exact hx) y hy
      | some current =>
        simp only [hc] at hx ⊢
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hc
        obtain ⟨new, hnew, hsub, hall, hndn⟩ := addNew_spec result (steps current)
        have hcur : current ∈ result := List.mem_of_getElem? hc
        refine orbit_go_closed good B hsteps hcount fuel _ _ (hndn hnd) ?_ ?_ (by omega) ?_
          x hx y hy
        · intro z hz
          rw [hnew] at hz
          rcases List.mem_append.1 hz with hz | hz
          · exact hgood z hz
          · exact hsteps current (hgood current hcur) z (hsub z hz)
        · rw [hnew, List.length_append]; omega
        · intro z hz w hw
          rw [hnew, List.take_append_of_le_length (by omega), List.take_add_one, hc] at hz
          rcases List.mem_append.1 hz with hz | hz
          · rw [hnew]; exact List.mem_append_left _ (hdone z hz w hw)
          · simp only [Option.toList_some, List.mem_singleton] at hz
            subst hz
            exact hall w hw

  /-- The staircases a search from the staircase `s` can reach: from its
  domain, with its boxes_and_offsets in some order. -/
  def Reachable (s g : Diagram P) : Prop := g.isStaircase = true ∧ g.dom = s.dom ∧
    (g.itemList.map (·.1)).Perm (s.itemList.map (·.1))

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  theorem reachable_self {s : Diagram P} (hs : s.isStaircase = true) : Reachable s s :=
    ⟨hs, rfl, List.Perm.refl _⟩

  omit [DecidableEq S.Box] in
  theorem reachable_steps [P.Discrete] {s g z : Diagram P} (hg : Reachable s g) (hz : z ∈ steps g) :
      Reachable s z :=
    ⟨steps_isStaircase hz, (steps_boundary hz).1.trans hg.2.1,
      (itemList_perm_of_steps hg.1 hz).trans hg.2.2⟩

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  /-- The boxes_and_offsets of a reachable staircase are a candidate. -/
  theorem itemList_mem_candidates [P.Discrete] {s g : Diagram P} (hss : s.isStaircase = true)
      (hg : Reachable s g) : g.itemList ∈ candidates (s.itemList.map (·.1))
        (s.dom.length + (s.inside.map fun l => l.dom.length + l.cod.length).sum) := by
    have hs := items_of_isStaircase hss
    obtain ⟨hgs, hgd, hgp⟩ := hg
    refine mem_candidates hgp fun i hi => ?_
    have h1 := offset_le g.composable (items_of_isStaircase hgs) i hi
    have h2 := sum_cod_le hs
    have h3 : (g.itemList.map (·.1.cod.length)).sum = (s.itemList.map (·.1.cod.length)).sum := by
      have := (hgp.map (fun c => c.cod.length)).sum_eq
      simpa [List.map_map, Function.comp_def] using this
    change i.2 ≤ g.dom.length + (g.itemList.map _).sum at h1
    change (s.itemList.map _).sum ≤ _ at h2
    rw [h3, hgd] at h1
    omega

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  /-- There are at most `orbitBound s` of them. -/
  theorem length_le_orbitBound [P.Discrete] {s : Diagram P} (hss : s.isStaircase = true)
      {r : List (Diagram P)} (hnd : r.Nodup) (hgood : ∀ g ∈ r, Reachable s g) :
      r.length ≤ orbitBound s := by
    have hsub : r.map itemList ⊆ candidates (s.itemList.map (·.1))
        (s.dom.length + (s.inside.map fun l => l.dom.length + l.cod.length).sum) := by
      intro I hI
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hI
      exact itemList_mem_candidates hss (hgood g hg)
    have hnd' : (r.map itemList).Nodup := hnd.map_on fun a ha b hb e =>
      eq_of_itemList (hgood a ha).1 (hgood b hb).1 ((hgood a ha).2.1.trans (hgood b hb).2.1.symm) e
    have := (hnd'.subperm hsub).length_le
    rw [List.length_map, length_candidates] at this
    have hn : (s.itemList.map (·.1)).length = itemCount s := by
      simp [itemList, itemCount, List.length_flatMap]
    rw [hn] at this
    exact this

  /-- The fuel suffices: the orbit is closed under steps. -/
  theorem orbit_closed [P.Discrete] {f x y : Diagram P} (hx : x ∈ orbit f) (hy : y ∈ steps x) :
      y ∈ orbit f := by
    have hss := staircase_isStaircase f
    unfold orbit at hx ⊢
    generalize f.staircase = s at hx hss ⊢
    exact orbit_go_closed (Reachable s) _ (fun _ hg _ hz => reachable_steps hg hz)
      (fun _ hnd hgood => length_le_orbitBound hss hnd hgood) _ [s] 0 (List.nodup_singleton s)
      (by simpa using reachable_self hss) (by simp) (by simp) (by simp) x hx y hy

  /-- The orbit is complete, and so decides the relation: an interchanger
  keeps a diagram in the orbit, either way, since it is undone by another,
  which needs discrete plumbing. -/
  theorem equiv_iff_mem_orbit [P.Discrete] {f g : Diagram P} : f ≈ g ↔ g.staircase ∈ orbit f := by
    constructor
    · intro h
      suffices key : ∀ x y : Diagram P, Relation.EqvGen (fun f g => g ∈ steps f) x y →
          (x.staircase ∈ orbit f ↔ y.staircase ∈ orbit f) from
        (key f g h).1 (orbit_go_mem _ _ _ (List.mem_singleton_self _))
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        rw [staircase_of_isStaircase (steps_isStaircase hxy)]
        by_cases hx : x.isStaircase = true
        · rw [staircase_of_isStaircase hx]
          exact ⟨fun hm => orbit_closed hm hxy, fun hm => orbit_closed hm (steps_symm hx hxy)⟩
        · have : y = x.to_staircases := by simpa [steps, hx] using hxy
          subst this
          simp [staircase, hx]
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    · intro h
      exact Setoid.trans (orbit_equiv h) (Setoid.symm (equiv_staircase g))

  instance [P.Discrete] : DecidableRel (α := Diagram P) (· ≈ ·) :=
    fun f g => decidable_of_iff (g.staircase ∈ orbit f) equiv_iff_mem_orbit.symm

  /-- Whether to interchange layers `i` and `i + 1` of a staircase:
  right interchangers move a box left of the one above, left ones right. -/
  def canMove (left : Bool) (d : Diagram P) (i : Nat) : Bool :=
    match d.inside.drop i with
    | l0 :: l1 :: _ => match l0.boxes_and_offsets, l1.boxes_and_offsets with
      | [(c0, off0)], [(c1, off1)] =>
        if left then decide (off0 + c0.cod.length ≤ off1)
        else decide (off1 + c1.dom.length ≤ off0)
      | _, _ => false
    | _ => false

  /-- The interchange `normalize` makes at layer `i`, if any. -/
  def moveAt? (left : Bool) (d : Diagram P) (i : Nat) : Option (Diagram P) :=
    if canMove left d i then d.swapAt? i left else none

  omit [DecidableEq S.Box] in
  theorem swapAt?_mem_steps {d d' : Diagram P} {i : Nat} {left : Bool}
      (h : d.swapAt? i left = some d') (hi : i + 1 < d.length) : d' ∈ steps d := by
    have hs : d.isStaircase = true := by
      by_contra hs
      simp [swapAt?, hs] at h
    simp only [steps, hs, ite_true, List.mem_flatMap, List.mem_range]
    exact ⟨i, by omega, List.mem_filterMap.2 ⟨left, by cases left <;> simp, h⟩⟩

  omit [DecidableEq S.Box] in
  theorem moveAt?_mem_steps {d d' : Diagram P} {i : Nat} {left : Bool}
      (h : moveAt? left d i = some d') (hi : i + 1 < d.length) : d' ∈ steps d := by
    unfold moveAt? at h
    split at h
    · exact swapAt?_mem_steps h hi
    · cases h

  /-- `Diagram.normalize`: the staircases first if they differ, then each
  interchange in turn, until a pass makes none or a diagram repeats, the
  repeat included last. -/
  def normalize (left : Bool := false) (f : Diagram P) : List (Diagram P) :=
    let first := if f.isStaircase then [] else [f.staircase]
    first ++ go ((orbitBound f.staircase + 2) * (f.staircase.length + 3)) f.staircase 0 false
      (f :: first)
  where
    go : Nat → Diagram P → Nat → Bool → List (Diagram P) → List (Diagram P)
      | 0, _, _, _, _ => []
      | fuel + 1, d, i, moved, seen =>
        if i + 1 < d.length then
          match moveAt? left d i with
          | some d' => if d' ∈ seen then [d'] else d' :: go fuel d' (i + 1) true (d' :: seen)
          | none => go fuel d (i + 1) moved seen
        else if moved then go fuel d 0 false seen else []

  /-- Each reduct is a step from the one before. -/
  theorem normalize_go_equiv {left : Bool} :
      ∀ (fuel : Nat) (d : Diagram P) (i : Nat) (moved : Bool) (seen : List (Diagram P)),
      ∀ x ∈ normalize.go left fuel d i moved seen, d ≈ x
    | 0, _, _, _, _, x, hx => by simp [normalize.go] at hx
    | fuel + 1, d, i, moved, seen, x, hx => by
      simp only [normalize.go] at hx
      split at hx
      · rename_i hi
        split at hx
        · rename_i d' hmove
          have hd : d ≈ d' := Relation.EqvGen.rel _ _ (moveAt?_mem_steps hmove hi)
          split at hx
          · rw [List.mem_singleton.1 hx]; exact hd
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact hd
            · exact Setoid.trans hd (normalize_go_equiv fuel d' _ _ _ x hx)
        · exact normalize_go_equiv fuel d _ _ _ x hx
      · split at hx
        · exact normalize_go_equiv fuel d _ _ _ x hx
        · simp at hx

  theorem normalize_equiv {left : Bool} {f x : Diagram P} (hx : x ∈ normalize left f) :
      f ≈ x := by
    simp only [normalize, List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · simp at hx
      · rw [List.mem_singleton.1 hx]; exact equiv_staircase f
    · exact Setoid.trans (equiv_staircase f) (normalize_go_equiv _ _ _ _ _ x hx)

  /-- Python's `normal_form` returns where no step repeats. -/
  def normalisable (f : Diagram P) : Prop := (f :: normalize false f).Nodup

  instance (f : Diagram P) : Decidable (normalisable f) :=
    inferInstanceAs (Decidable (List.Nodup _))

  /-- The last reduct, or the diagram itself when there is none. -/
  def lastReduct (f : Diagram P) : Diagram P := (f :: normalize false f).getLast (by simp)

  theorem lastReduct_equiv (f : Diagram P) : lastReduct f ≈ f := by
    have hall : ∀ x ∈ f :: normalize false f, f ≈ x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Setoid.refl _
      · exact normalize_equiv hx
    exact Setoid.symm (hall _ (List.getLast_mem _))

  /-- The last reduct, bundled with its original boundary. -/
  def normal_form (f : Diagram P) {_h : normalisable f} :
      CategoryTheory.ArrowBoundary.Hom (category (P := P)) f.dom f.cod :=
    ⟨lastReduct f, boundary_of_equiv (lastReduct_equiv f)⟩

  /-- No right interchanger applies: where a pass of `normalize` stops. -/
  def Irreducible (d : Diagram P) : Prop := d.isStaircase = true ∧ ∀ j, moveAt? false d j = none

  omit [DecidableEq S.Box] in
  theorem moveAt?_of_length_le {d : Diagram P} {j : Nat} {left : Bool} (h : d.length ≤ j + 1) :
      moveAt? left d j = none := by
    have hlen : (d.inside.drop j).length ≤ 1 := by
      simp only [List.length_drop]; change d.inside.length ≤ j + 1 at h; omega
    unfold moveAt? canMove
    split
    · rename_i l0 l1 rest hdrop
      rw [hdrop] at hlen; simp at hlen
    · rfl

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  theorem length_itemList {g : Diagram P} (h : g.isStaircase = true) :
      g.itemList.length = g.length := by
    simp only [itemList, List.length_flatMap, length]
    rw [List.map_congr_left (g := fun _ => 1) fun l hl => by
      obtain ⟨i, hi⟩ := items_of_isStaircase h l hl; simp [hi]]
    simp

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  theorem Reachable.length_eq {s g : Diagram P} (hs : s.isStaircase = true) (h : Reachable s g) :
      g.length = s.length := by
    rw [← length_itemList h.1, ← length_itemList hs]
    simpa using h.2.2.length_eq

  /-- What `normalize` has seen is reachable, but for the diagram it started
  from, so there are at most one more than `orbitBound`. -/
  theorem length_seen_le [P.Discrete] {s f : Diagram P} (hss : s.isStaircase = true)
      {seen : List (Diagram P)} (hnd : seen.Nodup) (h : ∀ x ∈ seen, Reachable s x ∨ x = f) :
      seen.length ≤ orbitBound s + 1 := by
    have hle := length_le_orbitBound hss (hnd.erase f) fun x hx => by
      rcases h x (List.mem_of_mem_erase hx) with hr | rfl
      · exact hr
      · exact absurd hx (hnd.not_mem_erase)
    by_cases hf : f ∈ seen
    · rw [List.length_erase_of_mem hf] at hle; omega
    · rw [List.erase_of_not_mem hf] at hle; omega

  /-- A run of `normalize` that repeats nothing and has the fuel for every
  reachable staircase, each followed by a pass, stops where no right
  interchanger applies. -/
  theorem go_irreducible [P.Discrete] {s f : Diagram P} (hss : s.isStaircase = true) :
      ∀ (fuel : Nat) (d : Diagram P) (i : Nat) (moved : Bool) (seen : List (Diagram P)),
      Reachable s d → seen.Nodup → (∀ x ∈ seen, Reachable s x ∨ x = f) →
      (moved = false → ∀ j < i, moveAt? false d j = none) → i ≤ s.length →
      (orbitBound s + 2 - seen.length) * (s.length + 3) + (if moved then s.length + 2 else 0)
        + (s.length + 1 - i) < fuel →
      (normalize.go false fuel d i moved seen).Nodup →
      (∀ x ∈ normalize.go false fuel d i moved seen, x ∉ seen) →
      ∀ x, (d :: normalize.go false fuel d i moved seen).getLast? = some x → Irreducible x
    | 0, _, _, _, _, _, _, _, _, _, hfuel, _, _, _, _ => by omega
    | fuel + 1, d, i, moved, seen, hd, hnd, hseen, hpass, hi, hfuel, hout, hdisj, x, hx => by
      have hdl := hd.length_eq hss
      have hB := length_seen_le hss hnd hseen
      simp only [normalize.go] at hout hdisj hx
      by_cases hil : i + 1 < d.length
      · simp only [hil, ite_true] at hout hdisj hx
        cases hmv : moveAt? false d i with
        | some d' =>
          simp only [hmv] at hout hdisj hx
          by_cases hmem : d' ∈ seen
          · simp only [hmem, ite_true] at hdisj
            exact absurd hmem (hdisj d' (by simp))
          simp only [hmem, ite_false, List.getLast?_cons_cons] at hout hdisj hx
          have hd' : Reachable s d' := reachable_steps hd (moveAt?_mem_steps hmv hil)
          have hnd' : (d' :: seen).Nodup := List.nodup_cons.2 ⟨hmem, hnd⟩
          have hseen' : ∀ x ∈ d' :: seen, Reachable s x ∨ x = f := by
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact .inl hd'
            · exact hseen x hx
          have hB' := length_seen_le hss hnd' hseen'
          simp only [List.length_cons] at hB'
          refine go_irreducible hss fuel d' (i + 1) true _ hd' hnd' hseen' (by simp) (by omega)
            ?_ (List.nodup_cons.1 hout).2 ?_ x ?_
          · have e : (orbitBound s + 2 - seen.length) * (s.length + 3) =
                (orbitBound s + 2 - (seen.length + 1)) * (s.length + 3) + (s.length + 3) := by
              rw [show orbitBound s + 2 - seen.length =
                orbitBound s + 2 - (seen.length + 1) + 1 by omega]
              exact Nat.succ_mul _ _
            simp only [List.length_cons, ite_true]
            cases moved <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hfuel <;> omega
          · intro x hx hx'
            rcases List.mem_cons.1 hx' with rfl | hx'
            · exact (List.nodup_cons.1 hout).1 hx
            · exact hdisj x (List.mem_cons_of_mem _ hx) hx'
          · exact hx
        | none =>
          simp only [hmv] at hout hdisj hx
          refine go_irreducible hss fuel d (i + 1) moved seen hd hnd hseen ?_ (by omega)
            (by cases moved <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hfuel ⊢ <;>
              omega) hout hdisj x hx
          intro hm j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hpass hm j hj
          · exact hmv
      · simp only [hil, ite_false] at hout hdisj hx
        cases moved with
        | true =>
          simp only [ite_true] at hout hdisj hfuel hx
          exact go_irreducible hss fuel d 0 false seen hd hnd hseen (by simp) (by omega)
            (by simp only [Bool.false_eq_true, ite_false]; omega) hout hdisj x hx
        | false =>
          simp only [Bool.false_eq_true, ite_false, List.getLast?_singleton, Option.some.injEq] at hx
          subst hx
          refine ⟨hd.1, fun j => ?_⟩
          by_cases hj : j < i
          · exact hpass rfl j hj
          · exact moveAt?_of_length_le (by omega)

  theorem normalize_def (left : Bool) (f : Diagram P) : normalize left f =
      (if f.isStaircase then [] else [f.staircase]) ++
        normalize.go left ((orbitBound f.staircase + 2) * (f.staircase.length + 3)) f.staircase 0
          false (f :: if f.isStaircase then [] else [f.staircase]) := rfl

  /-- Where it repeats nothing, `normalize` ends where no right interchanger
  applies. -/
  theorem lastReduct_irreducible [P.Discrete] {f : Diagram P} (hf : normalisable f) :
      Irreducible (lastReduct f) := by
    suffices key : ∀ x, (f :: normalize false f).getLast? = some x → Irreducible x from
      key _ (List.getLast?_eq_some_getLast _)
    unfold normalisable at hf
    rw [normalize_def] at hf ⊢
    have hss := staircase_isStaircase f
    have hsf : f.isStaircase = true → f.staircase = f := staircase_of_isStaircase
    generalize f.staircase = s at hf hss hsf ⊢
    have e1 : (orbitBound s + 2) * (s.length + 3) =
        (orbitBound s + 1) * (s.length + 3) + (s.length + 3) := Nat.succ_mul _ _
    have e2 : (orbitBound s + 1) * (s.length + 3) =
        orbitBound s * (s.length + 3) + (s.length + 3) := Nat.succ_mul _ _
    by_cases h : f.isStaircase = true
    · obtain rfl := hsf h
      simp only [h, ite_true, List.nil_append] at hf ⊢
      obtain ⟨hf1, hf2⟩ := List.nodup_cons.1 hf
      exact go_irreducible (f := s) hss _ s 0 false [s] (reachable_self hss) (List.nodup_singleton s)
        (by simp) (by simp) (by omega)
        (by simp only [List.length_singleton, Bool.false_eq_true, ite_false,
              show orbitBound s + 2 - 1 = orbitBound s + 1 by omega]; omega)
        hf2 (fun x hx hx' => hf1 (by rw [List.mem_singleton.1 hx'] at hx; exact hx))
    · simp only [h, Bool.false_eq_true, ite_false, List.singleton_append] at hf ⊢
      simp only [List.getLast?_cons_cons]
      obtain ⟨hf1, hf2⟩ := List.nodup_cons.1 hf
      obtain ⟨hs1, hs2⟩ := List.nodup_cons.1 hf2
      refine go_irreducible (f := f) hss _ s 0 false [f, s] (reachable_self hss)
        (List.nodup_cons.2 ⟨fun e => hf1 (by simp only [List.mem_singleton] at e; simp [e]),
          List.nodup_singleton s⟩) ?_ (by simp) (by omega)
        (by simp only [List.length_cons, List.length_nil, Bool.false_eq_true, ite_false,
              show orbitBound s + 2 - (0 + 1 + 1) = orbitBound s by omega]; omega)
        hs2 ?_
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .inr rfl
        · exact .inl (reachable_self hss)
      · intro x hx hx'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl
        · exact hf1 (List.mem_cons_of_mem _ hx)
        · exact hs1 hx

  /-! ## Uniqueness of the normal form

  `normalize` makes right interchangers. On the boxes_and_offsets of a staircase they are
  locally confluent: two at distant layers commute and two at adjacent layers
  close a hexagon. Each lifts to the staircase, and each interchanger of a
  staircase is a right interchanger one way or the other, so Newman's lemma
  makes the irreducible staircase of a class unique where right interchangers
  terminate, which Delpeuch and Vicary prove for boundary-connected diagrams
  (LMCS 18(1), 2022, Corollary 2.16), the one result cited here unproved. -/

end DisCoLean.Monoidal.Diagram

namespace DisCoLean.Monoidal.Diagram

  variable {S : Signature} {P : Plumbing S}

  /-- A right interchanger on boxes_and_offsets: the upper of boxes_and_offsets `k` and `k + 1` goes
  first when it is strictly left of the lower. -/
  def moveItems (I : List (Item P)) (k : Nat) : Option (List (Item P)) :=
    match I.drop k with
    | (c0, o0) :: (c1, o1) :: _ =>
      if o1 + c1.dom.length ≤ o0 then
        some (I.take k ++ (c1, o1) :: (c0, o0 + c1.cod.length - c1.dom.length) :: I.drop (k + 2))
      else none
    | _ => none

  /-- One right interchanger on boxes_and_offsets, anywhere. -/
  def MoveItems (I J : List (Item P)) : Prop := ∃ k, moveItems I k = some J

  theorem moveItems_zero (c0 : Layer.Component P) (o0 : Nat) (c1 : Layer.Component P) (o1 : Nat)
      (R : List (Item P)) : moveItems ((c0, o0) :: (c1, o1) :: R) 0 =
        if o1 + c1.dom.length ≤ o0 then
          some ((c1, o1) :: (c0, o0 + c1.cod.length - c1.dom.length) :: R) else none := by
    simp [moveItems]

  theorem moveItems_append (A I : List (Item P)) (k : Nat) :
      moveItems (A ++ I) (A.length + k) = (moveItems I k).map (A ++ ·) := by
    have hd : ∀ n, (A ++ I).drop (A.length + n) = I.drop n := fun n => by
      simp [List.drop_append]
    have ht : (A ++ I).take (A.length + k) = A ++ I.take k := by
      simp [List.take_append]
    unfold moveItems
    rw [hd k, ht, show A.length + k + 2 = A.length + (k + 2) by omega, hd]
    split
    · split <;> simp
    · rfl

  theorem moveItems_short {I : List (Item P)} {k : Nat} (h : I.length ≤ k + 1) :
      moveItems I k = none := by
    unfold moveItems
    have : (I.drop k).length ≤ 1 := by simp; omega
    split
    · rename_i hd; rw [hd] at this; simp at this
    · rfl

  theorem MoveItems.append_left (A : List (Item P)) {I J : List (Item P)} (h : MoveItems I J) :
      MoveItems (A ++ I) (A ++ J) := by
    obtain ⟨k, hk⟩ := h
    exact ⟨A.length + k, by rw [moveItems_append, hk]; rfl⟩

  /-- Two right interchangers at the bottom and anywhere above it join. -/
  theorem moveItems_join_zero {I J1 J2 : List (Item P)} {t : Nat} (h1 : moveItems I 0 = some J1)
      (h2 : moveItems I t = some J2) :
      Relation.Join (Relation.ReflTransGen MoveItems) J1 J2 := by
    match I, t with
    | [], _ => simp [moveItems] at h1
    | [_], _ => simp [moveItems] at h1
    | (ca, x) :: (cb, y) :: B, 0 =>
      rw [h1] at h2; cases h2; exact ⟨_, .refl, .refl⟩
    | (ca, x) :: (cb, y) :: B, 1 =>
      rw [moveItems_zero] at h1
      split_ifs at h1 with hab
      cases h1
      have h2' := h2
      rw [show ((ca, x) :: (cb, y) :: B : List (Item P)) = [(ca, x)] ++ ((cb, y) :: B) from rfl,
        show (1 : Nat) = [(ca, x)].length + 0 from rfl, moveItems_append] at h2'
      match B, h2' with
      | [], h2' => simp [moveItems] at h2'
      | (cc, z) :: B', h2' =>
        rw [moveItems_zero] at h2'
        by_cases hbc : z + cc.dom.length ≤ y
        swap
        · rw [ite_eq_right hbc] at h2'; cases h2'
        rw [ite_eq_left hbc] at h2'
        simp only [Option.map_some, Option.some.injEq] at h2'
        subst h2'
        refine ⟨(cc, z) :: (cb, y + cc.cod.length - cc.dom.length) ::
            (ca, x + cb.cod.length - cb.dom.length + cc.cod.length - cc.dom.length) :: B',
          .tail (b := (cb, y) :: (cc, z) :: (ca, x + cb.cod.length - cb.dom.length +
            cc.cod.length - cc.dom.length) :: B') (.single ⟨1, ?_⟩) ⟨0, ?_⟩,
          .tail (b := (cc, z) :: (ca, x + cc.cod.length - cc.dom.length) ::
            (cb, y + cc.cod.length - cc.dom.length) :: B') (.single ⟨0, ?_⟩) ⟨1, ?_⟩⟩
        · rw [show ((cb, y) :: (ca, x + cb.cod.length - cb.dom.length) :: (cc, z) :: B' :
              List (Item P)) = [(cb, y)] ++ ((ca, x + cb.cod.length - cb.dom.length) :: (cc, z) :: B')
              from rfl, show (1 : Nat) = [(cb, y)].length + 0 from rfl, moveItems_append,
            moveItems_zero, ite_eq_left (by omega)]
          rfl
        · rw [moveItems_zero, ite_eq_left (by omega)]
        · simp only [List.singleton_append]
          rw [moveItems_zero, ite_eq_left (by omega)]
        · rw [show ((cc, z) :: (ca, x + cc.cod.length - cc.dom.length) ::
                (cb, y + cc.cod.length - cc.dom.length) :: B' : List (Item P)) =
              [(cc, z)] ++ ((ca, x + cc.cod.length - cc.dom.length) ::
                (cb, y + cc.cod.length - cc.dom.length) :: B') from rfl,
            show (1 : Nat) = [(cc, z)].length + 0 from rfl, moveItems_append,
            moveItems_zero, ite_eq_left (by omega)]
          simp only [Option.map_some, List.singleton_append, Option.some.injEq, List.cons.injEq,
            Prod.mk.injEq, true_and, and_true]
          omega
    | (ca, x) :: (cb, y) :: B, t + 2 =>
      rw [moveItems_zero] at h1
      split_ifs at h1 with hab
      cases h1
      rw [show ((ca, x) :: (cb, y) :: B : List (Item P)) = [(ca, x), (cb, y)] ++ B from rfl,
        show t + 2 = [(ca, x), (cb, y)].length + t by simp; omega, moveItems_append] at h2
      obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.1 h2
      refine ⟨(cb, y) :: (ca, x + cb.cod.length - cb.dom.length) :: K,
        .single ⟨t + 2, ?_⟩, .single ⟨0, ?_⟩⟩
      · rw [show ((cb, y) :: (ca, x + cb.cod.length - cb.dom.length) :: B : List (Item P)) =
            [(cb, y), (ca, x + cb.cod.length - cb.dom.length)] ++ B from rfl,
          show t + 2 = [(cb, y), (ca, x + cb.cod.length - cb.dom.length)].length + t by simp; omega,
          moveItems_append, hK]
        rfl
      · simp only [List.cons_append, List.nil_append]
        rw [moveItems_zero, ite_eq_left hab]

  /-- Right interchangers on boxes_and_offsets are locally confluent. -/
  theorem moveItems_locallyConfluent : Relation.LocallyConfluent (MoveItems (P := P)) := by
    suffices key : ∀ (I J1 J2 : List (Item P)) (i j : Nat), i ≤ j → moveItems I i = some J1 →
        moveItems I j = some J2 → Relation.Join (Relation.ReflTransGen MoveItems) J1 J2 by
      rintro I J1 J2 ⟨i, h1⟩ ⟨j, h2⟩
      rcases Nat.le_total i j with hij | hij
      · exact key I J1 J2 i j hij h1 h2
      · obtain ⟨K, h1K, h2K⟩ := key I J2 J1 j i hij h2 h1
        exact ⟨K, h2K, h1K⟩
    intro I J1 J2 i j hij h1 h2
    have hi : i ≤ I.length := by
      by_contra hc; rw [moveItems_short (by omega)] at h1; cases h1
    obtain ⟨A, R, rfl, hA⟩ : ∃ A R, I = A ++ R ∧ A.length = i :=
      ⟨I.take i, I.drop i, (List.take_append_drop i I).symm, by simp; omega⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [← hA, show A.length = A.length + 0 from rfl, moveItems_append] at h1
    rw [← hA, moveItems_append] at h2
    obtain ⟨K1, hK1, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨K2, hK2, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨K, h1K, h2K⟩ := moveItems_join_zero hK1 hK2
    exact ⟨A ++ K, h1K.lift _ fun _ _ h => h.append_left A,
      h2K.lift _ fun _ _ h => h.append_left A⟩

end DisCoLean.Monoidal.Diagram

namespace DisCoLean.Monoidal.Layer

  variable {S : Signature} {P : Plumbing S}

end DisCoLean.Monoidal.Layer

namespace DisCoLean.Monoidal.Diagram

  variable {S : Signature} {P : Plumbing S}

  variable [DecidableEq S.Ob] [DecidableEq S.Box]

  /-- One right interchanger, a step of `normalize`. -/
  def Move (d e : Diagram P) : Prop := ∃ k, moveAt? false d k = some e

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  theorem flatMap_drop : ∀ {ls : List (Layer P)} (k : Nat), (∀ l ∈ ls, ∃ i, l.boxes_and_offsets = [i]) →
      (ls.flatMap Layer.boxes_and_offsets).drop k = (ls.drop k).flatMap Layer.boxes_and_offsets
    | [], _, _ => by simp
    | _ :: _, 0, _ => rfl
    | l :: ls, k + 1, h => by
      obtain ⟨i, hi⟩ := h l (by simp)
      simp only [List.flatMap_cons, hi, List.singleton_append, List.drop_succ_cons]
      exact flatMap_drop k (fun m hm => h m (by simp [hm]))

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  theorem flatMap_take : ∀ {ls : List (Layer P)} (k : Nat), (∀ l ∈ ls, ∃ i, l.boxes_and_offsets = [i]) →
      (ls.flatMap Layer.boxes_and_offsets).take k = (ls.take k).flatMap Layer.boxes_and_offsets
    | [], _, _ => by simp
    | _ :: _, 0, _ => by simp
    | l :: ls, k + 1, h => by
      obtain ⟨i, hi⟩ := h l (by simp)
      simp only [List.flatMap_cons, hi, List.singleton_append, List.take_succ_cons]
      rw [flatMap_take k (fun m hm => h m (by simp [hm]))]

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  theorem canMove_of {d : Diagram P} {k : Nat} {l0 l1 : Layer P} {rest : List (Layer P)}
      {c0 c1 : Layer.Component P} {off0 off1 : Nat} (hdrop : d.inside.drop k = l0 :: l1 :: rest)
      (h0 : l0.boxes_and_offsets = [(c0, off0)]) (h1 : l1.boxes_and_offsets = [(c1, off1)]) :
      canMove false d k = decide (off1 + c1.dom.length ≤ off0) := by
    unfold canMove; rw [hdrop]; simp [h0, h1]

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  theorem interchangeOffsets_right {c0 c1 : Layer.Component P} {off0 off1 : Nat}
      (h : off1 + c1.dom.length ≤ off0) : interchangeOffsets c0 off0 c1 off1 false =
        some (off0 + c1.cod.length - c1.dom.length, off1) := by
    simp [interchangeOffsets, h]

  omit [DecidableEq S.Box] in
  theorem ofLayers?_of {X : Ty S} {ls : List (Layer P)} (h : Cat.Composable (Layer.graph P) X ls) :
      ofLayers? X ls = some ⟨X, ls, h⟩ := by
    unfold ofLayers?
    split
    · rfl
    · exact absurd h ‹_›

  omit [DecidableEq S.Box] in
  /-- A right interchanger of a staircase with discrete plumbing never fails. -/
  theorem swapAt?_right [P.Discrete] {d : Diagram P} {k : Nat} {l0 l1 : Layer P}
      {c0 c1 : Layer.Component P} {off0 off1 : Nat} (hd : d.isStaircase = true)
      (hdrop : d.inside.drop k = l0 :: l1 :: d.inside.drop (k + 2))
      (h0 : l0.boxes_and_offsets = [(c0, off0)]) (h1 : l1.boxes_and_offsets = [(c1, off1)])
      (hc : off1 + c1.dom.length ≤ off0) : ∃ e, d.swapAt? k false = some e := by
    obtain ⟨b0, rfl⟩ := Layer.isBox_of_items h0
    obtain ⟨b1, rfl⟩ := Layer.isBox_of_items h1
    have hfc : Cat.Composable (Layer.graph P) d.dom
        (d.inside.take k ++ l0 :: l1 :: d.inside.drop (k + 2)) := by
      rw [← hdrop, List.take_append_drop]; exact d.composable
    have hsplit := Cat.Arrow.composable_append.1 hfc
    have htc := hsplit.1
    have hl0 : l0.dom = _ := hsplit.2.1
    have hl1 : l1.dom = l0.cod := hsplit.2.2.1
    have hdc := hsplit.2.2.2
    obtain ⟨A0, B0, hd0, hc0, hA0⟩ := Layer.boundary_of_items h0
    obtain ⟨A1, B1, hd1, hc1, hA1⟩ := Layer.boundary_of_items h1
    have hc' : (A1 ++ (Layer.Component.box b1 : Layer.Component P).dom.inside) ++ B1 =
        A0 ++ ((Layer.Component.box b0 : Layer.Component P).cod.inside ++ B0) := by
      have e : l1.dom.inside = l0.cod.inside := by rw [hl1]
      rw [hd1, hc0] at e
      simpa using e
    simp only [Ty.length] at hc
    obtain ⟨M, rfl, rfl⟩ := split_of_le hc' (by simp; omega)
    obtain ⟨m0, hm0⟩ := Layer.decode_layer?_box (P := P) l0.dom b1 off1
    obtain ⟨hm0d, hm0c, -⟩ := Layer.decode_layer?_boundary hm0
    rw [hd0, show A1 ++ (Layer.Component.box b1 : Layer.Component P).dom.inside ++ M ++
        (Layer.Component.box b0 : Layer.Component P).dom.inside ++ B0 =
        A1 ++ (Layer.Component.box b1 : Layer.Component P).dom.inside ++
        (M ++ (Layer.Component.box b0 : Layer.Component P).dom.inside ++ B0) by simp,
      replaceAt_eq (d := (Layer.Component.box b1 : Layer.Component P).dom.length) hA1.symm rfl]
      at hm0d hm0c
    obtain ⟨m1, hm1⟩ := Layer.decode_layer?_box (P := P) m0.cod b0
      (off0 + (Layer.Component.box b1 : Layer.Component P).cod.length -
        (Layer.Component.box b1 : Layer.Component P).dom.length)
    obtain ⟨hm1d, hm1c, -⟩ := Layer.decode_layer?_boundary hm1
    rw [hm0c, show A1 ++ (Layer.Component.box b1 : Layer.Component P).cod.inside ++
        (M ++ (Layer.Component.box b0 : Layer.Component P).dom.inside ++ B0) =
        (A1 ++ (Layer.Component.box b1 : Layer.Component P).cod.inside ++ M) ++
        (Layer.Component.box b0 : Layer.Component P).dom.inside ++ B0 by simp,
      replaceAt_eq (d := (Layer.Component.box b0 : Layer.Component P).dom.length)
        (by simp [Ty.length] at hA0 ⊢; omega) rfl] at hm1d hm1c
    have em0d : m0.dom = l0.dom := Ty.ext_inside (by rw [hm0d, hd0]; simp)
    have em1d : m1.dom = m0.cod := Ty.ext_inside (by rw [hm1d, hm0c]; simp)
    have em1c : m1.cod = l1.cod := Ty.ext_inside (by rw [hm1c, hc1]; simp)
    have hmc : Cat.Composable (Layer.graph P) l0.dom [m0, m1] := ⟨em0d, em1d, trivial⟩
    have hmid : decode? l0.dom [(.box b1, off1), (.box b0,
        off0 + (Layer.Component.box b1 : Layer.Component P).cod.length -
          (Layer.Component.box b1 : Layer.Component P).dom.length)] =
        some ⟨l0.dom, [m0, m1], hmc⟩ := by
      have hgo : decode?.go l0.dom [(.box b1, off1), (.box b0,
          off0 + (Layer.Component.box b1 : Layer.Component P).cod.length -
            (Layer.Component.box b1 : Layer.Component P).dom.length)] = some [m0, m1] := by
        simp [decode?.go, hm0, hm1]
      simp only [decode?, hgo, Option.bind_eq_bind, Option.bind_some]
      exact ofLayers?_of hmc
    have hcomp : Cat.Composable (Layer.graph P) d.dom
        (d.inside.take k ++ [m0, m1] ++ d.inside.drop (k + 2)) := by
      rw [List.append_assoc, Cat.Arrow.composable_append, Cat.Arrow.composable_append]
      exact ⟨htc, ⟨em0d.trans hl0, em1d, trivial⟩, by
        show Cat.Composable (Layer.graph P) m1.cod (d.inside.drop (k + 2))
        rw [em1c]; exact hdc⟩
    exact ⟨_, swapAt?_of hd hdrop h0 h1 (interchangeOffsets_right hc) hmid (ofLayers?_of hcomp)⟩

  omit [DecidableEq S.Box] in
  theorem lt_length_of_moveAt? {d e : Diagram P} {k : Nat} (h : moveAt? false d k = some e) :
      k + 1 < d.length := by
    by_contra hc; rw [moveAt?_of_length_le (by omega)] at h; cases h

  omit [DecidableEq S.Box] in
  theorem Move.boundary [P.Discrete] {d e : Diagram P} (h : Move d e) :
      e.isStaircase = true ∧ e.dom = d.dom := by
    obtain ⟨k, hk⟩ := h
    have hs := moveAt?_mem_steps hk (lt_length_of_moveAt? hk)
    exact ⟨steps_isStaircase hs, (steps_boundary hs).1⟩

  omit [DecidableEq S.Box] in
  /-- A right interchanger of a staircase is one of its boxes_and_offsets. -/
  theorem moveAt?_itemList [P.Discrete] {d e : Diagram P} {k : Nat}
      (h : moveAt? false d k = some e) : moveItems d.itemList k = some e.itemList := by
    have hk := lt_length_of_moveAt? h
    have he : e.isStaircase = true := (Move.boundary ⟨k, h⟩).1
    unfold moveAt? at h
    split at h
    swap
    · cases h
    rename_i hc
    have hd : d.isStaircase = true := by
      by_contra hs; simp [swapAt?, hs] at h
    obtain ⟨l0, l1, m0, m1, c0, c1, off0, off1, o0, o1, hfin, hgin, hfdrop, -, h0, h1, hi0, hi1,
      ho, -, -⟩ := swapAt?_discrete he h
    rw [canMove_of hfdrop h0 h1, decide_eq_true_eq] at hc
    rw [interchangeOffsets_right hc, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    have hAl : ((d.inside.take k).flatMap Layer.boxes_and_offsets).length = k := by
      rw [← flatMap_take k (items_of_isStaircase hd), List.length_take]
      have := length_itemList hd
      simp only [itemList] at this
      rw [this]; simp only [length] at hk ⊢; omega
    have hdI : d.itemList = (d.inside.take k).flatMap Layer.boxes_and_offsets ++
        (c0, off0) :: (c1, off1) :: (d.inside.drop (k + 2)).flatMap Layer.boxes_and_offsets := by
      unfold itemList; conv_lhs => rw [hfin]
      simp [List.flatMap_append, h0, h1]
    have heI : e.itemList = (d.inside.take k).flatMap Layer.boxes_and_offsets ++
        (c1, off1) :: (c0, off0 + c1.cod.length - c1.dom.length) ::
          (d.inside.drop (k + 2)).flatMap Layer.boxes_and_offsets := by
      unfold itemList; rw [hgin]; simp [List.flatMap_append, hi0, hi1]
    generalize (d.inside.take k).flatMap Layer.boxes_and_offsets = A at hdI heI hAl
    generalize (d.inside.drop (k + 2)).flatMap Layer.boxes_and_offsets = D at hdI heI
    rw [hdI, heI, show k = A.length + 0 by omega, moveItems_append, moveItems_zero, ite_eq_left hc]
    rfl

  omit [DecidableEq S.Box] in
  /-- A right interchanger of the boxes_and_offsets of a staircase is one of the staircase. -/
  theorem moveAt?_of_moveItems [P.Discrete] {d : Diagram P} (hd : d.isStaircase = true) {k : Nat}
      {J : List (Item P)} (h : moveItems d.itemList k = some J) :
      ∃ e, moveAt? false d k = some e := by
    unfold moveItems at h
    split at h
    swap
    · cases h
    rename_i c0 o0 c1 o1 R hI
    split_ifs at h with hc
    have hs := items_of_isStaircase hd
    rw [itemList, flatMap_drop k hs] at hI
    obtain ⟨l0, l1, h0, h1, hdrop⟩ : ∃ l0 l1, l0.boxes_and_offsets = [(c0, o0)] ∧ l1.boxes_and_offsets = [(c1, o1)] ∧
        d.inside.drop k = l0 :: l1 :: d.inside.drop (k + 2) := by
      have hs' : ∀ l ∈ d.inside.drop k, ∃ i, l.boxes_and_offsets = [i] :=
        fun l hl => hs l (List.mem_of_mem_drop hl)
      have hdd : d.inside.drop (k + 2) = (d.inside.drop k).drop 2 := by
        rw [List.drop_drop]
      rw [hdd]
      match hL : d.inside.drop k, hs', hI with
      | [], _, hI => simp at hI
      | [l], hs', hI =>
        obtain ⟨i, hi⟩ := hs' l (by simp)
        simp [hi] at hI
      | l0 :: l1 :: rest, hs', hI =>
        obtain ⟨i0, hi0⟩ := hs' l0 (by simp)
        obtain ⟨i1, hi1⟩ := hs' l1 (by simp)
        simp only [List.flatMap_cons, hi0, hi1, List.singleton_append, List.cons.injEq] at hI
        exact ⟨l0, l1, hI.1 ▸ hi0, hI.2.1 ▸ hi1, rfl⟩
    have hcm : canMove false d k = true := by rw [canMove_of hdrop h0 h1]; simpa using hc
    obtain ⟨e, he⟩ := swapAt?_right hd hdrop h0 h1 hc
    exact ⟨e, by simp [moveAt?, hcm, he]⟩

  omit [DecidableEq S.Box] in
  /-- Right interchangers of boxes_and_offsets lift to the staircase. -/
  theorem lift_moveItems [P.Discrete] {d : Diagram P} (hd : d.isStaircase = true)
      {K : List (Item P)} (h : Relation.ReflTransGen MoveItems d.itemList K) :
      ∃ e, Relation.ReflTransGen Move d e ∧ e.isStaircase = true ∧ e.dom = d.dom ∧
        e.itemList = K := by
    induction h with
    | refl => exact ⟨d, .refl, hd, rfl, rfl⟩
    | tail _ hJK ih =>
      obtain ⟨e, hde, he, hed, rfl⟩ := ih
      obtain ⟨k, hk⟩ := hJK
      obtain ⟨e', he'⟩ := moveAt?_of_moveItems he hk
      have hI := moveAt?_itemList he'
      rw [hk, Option.some.injEq] at hI
      obtain ⟨hs', hd'⟩ := Move.boundary ⟨k, he'⟩
      exact ⟨e', hde.tail ⟨k, he'⟩, hs', hd'.trans hed, hI.symm⟩

  omit [DecidableEq S.Box] in
  /-- Right interchangers are locally confluent: two from one staircase meet
  again, by commuting or around a hexagon (Delpeuch and Vicary, Lemma 4.1). -/
  theorem move_locallyConfluent [P.Discrete] : Relation.LocallyConfluent (Move (P := P)) := by
    intro d d1 d2 h1 h2
    obtain ⟨hs1, hd1⟩ := Move.boundary h1
    obtain ⟨hs2, hd2⟩ := Move.boundary h2
    obtain ⟨i, hi⟩ := h1
    obtain ⟨j, hj⟩ := h2
    obtain ⟨K, h1K, h2K⟩ := moveItems_locallyConfluent _ _ _
      ⟨i, moveAt?_itemList hi⟩ ⟨j, moveAt?_itemList hj⟩
    obtain ⟨e1, hd1e, hes1, hed1, hK1⟩ := lift_moveItems hs1 h1K
    obtain ⟨e2, hd2e, hes2, hed2, hK2⟩ := lift_moveItems hs2 h2K
    have : e1 = e2 :=
      eq_of_itemList hes1 hes2 (by rw [hed1, hed2, hd1, hd2]) (hK1.trans hK2.symm)
    subst this
    exact ⟨e1, hd1e, hd2e⟩

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  theorem interchangeOffsets_cases {c0 c1 : Layer.Component P} {off0 off1 o0 o1 : Nat}
      {left : Bool} (h : interchangeOffsets c0 off0 c1 off1 left = some (o0, o1)) :
      (off0 + c0.cod.length ≤ off1 ∧ o0 = off0 ∧ o1 = off1 + c0.dom.length - c0.cod.length) ∨
      (off1 + c1.dom.length ≤ off0 ∧ o0 = off0 + c1.cod.length - c1.dom.length ∧ o1 = off1 ∧
        ¬(off0 + c0.cod.length ≤ off1 ∧ (left = true ∨ ¬off1 + c1.dom.length ≤ off0))) := by
    unfold interchangeOffsets at h
    dsimp only at h
    split_ifs at h with h1 h2 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h
    · obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at h1
      exact .inl ⟨h1.1, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at h1 h2
      exact .inr ⟨h2, rfl, rfl, h1⟩

  omit [DecidableEq S.Box] in
  /-- Every interchanger of a staircase is a right interchanger one way or the
  other. -/
  theorem steps_move [P.Discrete] {f g : Diagram P} (hf : f.isStaircase = true)
      (h : g ∈ steps f) : Move f g ∨ Move g f := by
    have hg := steps_isStaircase h
    unfold steps at h
    rw [ite_eq_left hf] at h
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
    obtain ⟨k, -, left, -, hg'⟩ := h
    obtain ⟨l0, l1, m0, m1, c0, c1, off0, off1, o0, o1, -, -, hfdrop, hgdrop, h0, h1, hi0, hi1,
      ho, hfwd, hback⟩ := swapAt?_discrete hg hg'
    rcases interchangeOffsets_cases ho with ⟨hl, e0, e1⟩ | ⟨hr, e0, e1, -⟩
    · right
      have hc : o0 + c0.dom.length ≤ o1 := by omega
      have hcm : canMove false g k = true := by rw [canMove_of hgdrop hi0 hi1]; simpa using hc
      refine ⟨k, ?_⟩
      simp only [moveAt?, hcm, ite_true]
      refine hback false ?_
      rw [interchangeOffsets_right hc]
      congr 2
      omega
    · left
      have hcm : canMove false f k = true := by rw [canMove_of hfdrop h0 h1]; simpa using hr
      refine ⟨k, ?_⟩
      simp only [moveAt?, hcm, ite_true]
      refine hfwd false ?_
      rw [interchangeOffsets_right hr, e0, e1]

  omit [DecidableEq S.Box] in
  /-- InterchangeEquation diagrams have staircases related by right interchangers. -/
  theorem eqvGen_move [P.Discrete] {x y : Diagram P} (h : x ≈ y) :
      Relation.EqvGen Move x.staircase y.staircase := by
    change Relation.EqvGen _ x y at h
    induction h with
    | rel x y hxy =>
      have hy := steps_isStaircase hxy
      by_cases hx : x.isStaircase = true
      · rw [staircase_of_isStaircase hx, staircase_of_isStaircase hy]
        rcases steps_move hx hxy with h | h
        · exact .rel _ _ h
        · exact .symm _ _ (.rel _ _ h)
      · have : y = x.to_staircases := by simpa [steps, hx] using hxy
        have hxs : x.staircase = y := by rw [this]; simp [staircase, hx]
        rw [hxs, staircase_of_isStaircase hy]
        exact .refl _
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

  omit [DecidableEq S.Box] in
  theorem Move.isStaircase {d e : Diagram P} (h : Move d e) : d.isStaircase = true := by
    obtain ⟨k, hk⟩ := h
    by_contra hs
    simp [moveAt?, swapAt?, hs] at hk

  omit [DecidableEq S.Box] in
  /-- A class of right interchangers is one diagram or staircases. -/
  theorem eqvGen_move_isStaircase [P.Discrete] {a b : Diagram P} (h : Relation.EqvGen Move a b) :
      a = b ∨ a.isStaircase = true ∧ b.isStaircase = true := by
    induction h with
    | rel x y hxy => exact .inr ⟨hxy.isStaircase, hxy.boundary.1⟩
    | refl => exact .inl rfl
    | symm _ _ _ ih => rcases ih with rfl | ⟨h1, h2⟩ <;> simp_all
    | trans _ _ _ _ _ ih ih' =>
      rcases ih with rfl | ⟨h1, h2⟩ <;> rcases ih' with rfl | ⟨h3, h4⟩ <;> simp_all

  omit [DecidableEq S.Box] in
  /-- What right interchangers reach from a staircase is reachable. -/
  theorem reachable_of_move [P.Discrete] {x y : Diagram P} (hx : x.isStaircase = true)
      (h : Relation.ReflTransGen Move x y) : Reachable x y := by
    induction h with
    | refl => exact reachable_self hx
    | tail _ hyz ih =>
      obtain ⟨k, hk⟩ := hyz
      exact reachable_steps ih (moveAt?_mem_steps hk (lt_length_of_moveAt? hk))

  omit [DecidableEq S.Ob] [DecidableEq S.Box] in
  /-- The staircases reachable from a staircase are finitely many. -/
  theorem finite_reachable [P.Discrete] {s : Diagram P} (hss : s.isStaircase = true) :
      {g | Reachable s g}.Finite := by
    refine Set.Finite.of_finite_image (f := itemList) ((candidates (s.itemList.map (·.1))
      (s.dom.length + (s.inside.map fun l => l.dom.length + l.cod.length).sum)).finite_toSet.subset
      ?_) fun a ha b hb e => eq_of_itemList ha.1 hb.1 (ha.2.1.trans hb.2.1.symm) e
    rintro _ ⟨g, hg, rfl⟩
    exact itemList_mem_candidates hss hg

  /-- One item of `componentLabels`: its inputs, their components and itself
  become one component, the least label among them, and its outputs carry it. -/
  def labelItem (state : List Nat × List Nat × Nat) (i : Item P) : List Nat × List Nat × Nat :=
    let (wires, boxes_and_offsets, next) := state
    let inputs := (wires.drop i.2).take i.1.dom.length
    let m := inputs.foldl min next
    let f l := if l ∈ inputs then m else l
    ((wires.take i.2).map f ++ List.replicate i.1.cod.length m ++
      (wires.drop (i.2 + i.1.dom.length)).map f, boxes_and_offsets.map f ++ [m], next + 1)

  /-- The connected component of each item, with `0` for the boundary: the
  wires of the domain start on it and those of the codomain end on it. -/
  def componentLabels (width : Nat) (I : List (Item P)) : List Nat :=
    let (wires, boxes_and_offsets, _) := I.foldl labelItem (List.replicate width 0, [], 1)
    boxes_and_offsets.map fun l => if l ∈ wires then 0 else l

  /-- Delpeuch and Vicary's boundary-connectedness (Definition 2.15): every box
  is connected to the boundary, or the diagram is connected, which with boxes
  on no wire of its domain means one component. -/
  def is_boundary_connected (f : Diagram P) : Bool :=
    let ls := componentLabels f.dom.length f.itemList
    ls.all (· == 0) || (f.dom.length == 0 && ls.all (· == ls.headD 0))

  /-- Right interchangers have no cycle on the class of a boundary-connected
  diagram: they terminate there, by Delpeuch and Vicary, Normalization for
  planar string diagrams and a quadratic equivalence algorithm, LMCS 18(1),
  2022, Theorem 2.14 for connected diagrams and Corollary 2.16 for
  boundary-connected ones. Not proved here. Python agrees on every class of
  staircases of up to four boxes on at most two wires. -/
  theorem not_cycle_of_is_boundary_connected [P.Discrete] {a x : Diagram P}
      (ha : a.is_boundary_connected = true) (hx : a ≈ x) : ¬Relation.TransGen Move x x := sorry

  omit [DecidableEq S.Box] in
  theorem equiv_of_eqvGen_move {x y : Diagram P} (h : Relation.EqvGen Move x y) : x ≈ y :=
    Relation.EqvGen.mono (fun _ _ ⟨_k, hk⟩ => moveAt?_mem_steps hk (lt_length_of_moveAt? hk)) _ _ h

  /-- Right interchangers terminate on the class of a boundary-connected
  diagram: the class is finite and has no cycle. -/
  theorem acc_of_is_boundary_connected [P.Discrete] {a n : Diagram P}
      (ha : a.is_boundary_connected = true) (hn : n.isStaircase = true) (han : a ≈ n) :
      ∀ x, Relation.EqvGen Move n x → Acc (fun y x => Move x y) x := by
    intro x hx
    have hxs : x.isStaircase = true := by
      rcases eqvGen_move_isStaircase hx with rfl | ⟨-, h⟩
      exacts [hn, h]
    refine Relation.acc_of_finite_of_acyclic ((finite_reachable hxs).subset
      fun y hy => reachable_of_move hxs hy) fun y hy => not_cycle_of_is_boundary_connected ha ?_
    exact Setoid.trans han (equiv_of_eqvGen_move
      (hx.trans _ _ _ (Relation.EqvGen.reflTransGen_le_eqvGen (r := Move) _ _ hy)))

  /-- An interchange class of a boundary-connected diagram has at most one
  staircase where no right interchanger applies: right interchangers are
  locally confluent (Delpeuch and Vicary, Lemma 4.1) and terminate there, so
  they are confluent by Newman's lemma (their Theorem 4.2). -/
  theorem irreducible_unique [P.Discrete] {a n m : Diagram P} (ha : a.is_boundary_connected = true)
      (han : a ≈ n) (hn : Irreducible n) (hm : Irreducible m) (h : n ≈ m) : n = m := by
    have hnm := eqvGen_move h
    rw [staircase_of_isStaircase hn.1, staircase_of_isStaircase hm.1] at hnm
    obtain ⟨c, hnc, hmc⟩ :=
      move_locallyConfluent.join_of_eqvGen (acc_of_is_boundary_connected ha hn.1 han) (.refl _) hnm
    have stuck : ∀ {x y : Diagram P}, Irreducible x → Relation.ReflTransGen Move x y → y = x :=
      fun hx hxy => by
        rcases hxy.cases_head with rfl | ⟨z, ⟨k, hk⟩, -⟩
        · rfl
        · rw [hx.2 k] at hk; cases hk
    rw [← stuck hn hnc, stuck hm hmc]

end DisCoLean.Monoidal.Diagram

namespace DisCoLean.Monoidal.Diagram

  variable {S : Signature} {P : Plumbing S} [DecidableEq S.Ob] [DecidableEq S.Box]

  /-- InterchangeEquation boundary-connected diagrams have the same normal form,
  wherever no step repeats. -/
  theorem lastReduct_eq_of_equiv [P.Discrete] {f g : Diagram P} (hbc : f.is_boundary_connected = true)
      (hf : normalisable f) (hg : normalisable g) (h : f ≈ g) : lastReduct f = lastReduct g :=
    irreducible_unique hbc (Setoid.symm (lastReduct_equiv f)) (lastReduct_irreducible hf)
      (lastReduct_irreducible hg)
      (Setoid.trans (lastReduct_equiv f) (Setoid.trans h (Setoid.symm (lastReduct_equiv g))))

  /-- On boundary-connected diagrams where no step repeats, the normal form
  decides the relation. -/
  instance [P.Discrete] : Normalising (category (P := P)).toArrowBoundary where
    normalisable f := f.is_boundary_connected = true ∧ normalisable f
    normalForm f h := normal_form f (_h := h.2)
    sound f _ := lastReduct_equiv f
    complete f g hf hg := ⟨lastReduct_eq_of_equiv hf.1 hf.2 hg.2, fun h =>
      Setoid.trans (Setoid.symm (lastReduct_equiv f))
        (show lastReduct f ≈ g from (show lastReduct f = lastReduct g from h) ▸
          lastReduct_equiv g)⟩

end DisCoLean.Monoidal.Diagram

/-! ## Bifunctoriality up to interchange

On the boxes_and_offsets of their staircases, the two sides of the interchange law
differ by the boxes_and_offsets of `h`, which come after those of `g` on one side and
before them on the other. Each item of `h` fits in the wires on the left of
`g`, so it slides below each item of `g` by a right interchanger, which
shifts that item by the change of width. This needs discrete plumbing: a
whiskered permutation is one item as wide as its type, which nothing
interchanges with, in Python as here. -/

namespace DisCoLean.Monoidal.Diagram

  variable {S : Signature} {P : Plumbing S} [DecidableEq S.Ob]

  omit [DecidableEq S.Ob] in
  theorem fits_itemList (f : Diagram P) : Fits f.dom.inside f.itemList := fits_layers f.composable

  omit [DecidableEq S.Ob] in
  theorem foldItems_itemList (f : Diagram P) : foldItems f.dom.inside f.itemList = f.cod.inside :=
    foldItems_layers f.composable

  /-- Items moved right by `s`: what whiskering on the left by `s` wires does. -/
  def shiftItems (s : Nat) (I : List (Item P)) : List (Item P) := I.map fun i => (i.1, i.2 + s)

  omit [DecidableEq S.Ob] in
  theorem MoveItems.append_right (R : List (Item P)) {I J : List (Item P)} (h : MoveItems I J) :
      MoveItems (I ++ R) (J ++ R) := by
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    unfold moveItems at hk ⊢
    have hlen : k ≤ I.length := by
      by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at hk; simp at hk
    rw [List.drop_append_of_le_length hlen]
    split at hk
    · rename_i c0 o0 c1 o1 rest hdrop
      have h2 : k + 2 ≤ I.length := by
        have := congrArg List.length hdrop; simp at this; omega
      rw [hdrop]
      split_ifs at hk with hc
      cases hk
      simp only [List.cons_append, hc, ite_true, List.take_append_of_le_length hlen,
        List.drop_append_of_le_length h2, List.append_assoc]
    · cases hk

  omit [DecidableEq S.Ob] in
  /-- An item that fits in the `w` wires on the left slides below boxes_and_offsets moved
  right by `w`, which move right by the change of width. -/
  theorem slide_one (c : Layer.Component P) (o w : Nat) (hw : o + c.dom.length ≤ w) :
      ∀ G : List (Item P), Relation.ReflTransGen MoveItems (shiftItems w G ++ [(c, o)])
        ((c, o) :: shiftItems (w + c.cod.length - c.dom.length) G)
    | [] => .refl
    | (c', o') :: G => by
      show Relation.ReflTransGen MoveItems ((c', o' + w) :: (shiftItems w G ++ [(c, o)]))
        ((c, o) :: (c', o' + (w + c.cod.length - c.dom.length)) ::
          shiftItems (w + c.cod.length - c.dom.length) G)
      refine ((slide_one c o w hw G).lift (fun I => [(c', o' + w)] ++ I)
        fun _ _ h => h.append_left _).tail ⟨0, ?_⟩
      simp only [List.singleton_append]
      rw [moveItems_zero, ite_eq_left (by omega)]
      congr 4
      omega

  omit [DecidableEq S.Ob] in
  /-- Items that fit from the word `W` slide below boxes_and_offsets moved right by its
  width, which end moved right by the width they reach. -/
  theorem slide (G : List (Item P)) : ∀ (W : List S.Ob) (H : List (Item P)), Fits W H →
      Relation.ReflTransGen MoveItems (shiftItems W.length G ++ H)
        (H ++ shiftItems (foldItems W H).length G)
    | W, [], _ => by simpa [foldItems] using Relation.ReflTransGen.refl
    | W, (c, o) :: H, ⟨hfit, _, hH⟩ => by
      have h1 := (slide_one c o W.length hfit G).lift (· ++ H) fun _ _ h => h.append_right H
      have hlen : (replaceAt W o c.dom.length c.cod.inside).length =
          W.length + c.cod.length - c.dom.length := by
        simp only [replaceAt, List.length_append, List.length_take, List.length_drop, Ty.length]
        simp only [Ty.length] at hfit
        omega
      have h2 := (slide G _ H hH).lift ((c, o) :: ·) fun _ _ h => h.append_left [(c, o)]
      rw [hlen] at h2
      simpa [List.append_assoc, foldItems] using h1.trans h2

  /-! ### The boxes_and_offsets of whiskered layers -/

  omit [DecidableEq S.Ob] in
  theorem isWires_plumbing [P.Discrete] (p : P.Ar) :
      (Layer.Component.plumbing p : Layer.Component P).isWires = true := by
    simp only [Layer.Component.isWires, decide_eq_true_eq]; exact Plumbing.Discrete.eq_id p

  omit [DecidableEq S.Ob] in
  theorem itemsFrom_cons_wires {c : Layer.Component P} (h : c.isWires = true) (n : Nat)
      (cs : List (Layer.Component P)) :
      Layer.itemsFrom n (c :: cs) = Layer.itemsFrom (n + c.dom.length) cs := by
    simp [Layer.itemsFrom, h]

  omit [DecidableEq S.Ob] in
  theorem itemsFrom_cons_item {c : Layer.Component P} (h : c.isWires = false) (n : Nat)
      (cs : List (Layer.Component P)) :
      Layer.itemsFrom n (c :: cs) = (c, n) :: Layer.itemsFrom (n + c.cod.length) cs := by
    simp [Layer.itemsFrom, h]

  omit [DecidableEq S.Ob] in
  theorem itemsFrom_add (m : Nat) : ∀ (n : Nat) (cs : List (Layer.Component P)),
      Layer.itemsFrom (n + m) cs = shiftItems m (Layer.itemsFrom n cs)
    | _, [] => rfl
    | n, c :: cs => by
      by_cases h : c.isWires = true
      · simp only [Layer.itemsFrom, h, ite_true]
        rw [show n + m + c.dom.length = n + c.dom.length + m by omega]
        exact itemsFrom_add m _ cs
      · simp only [Layer.itemsFrom, h, Bool.false_eq_true, ite_false, shiftItems, List.map_cons]
        rw [show n + m + c.cod.length = n + c.cod.length + m by omega, itemsFrom_add m _ cs]
        rfl

  omit [DecidableEq S.Ob] in
  theorem isBox_of_mem_itemsFrom [P.Discrete] : ∀ {n : Nat} {cs : List (Layer.Component P)}
      {i : Item P}, i ∈ Layer.itemsFrom n cs → ∃ b, i.1 = .box b
    | _, [], _, h => by simp [Layer.itemsFrom] at h
    | n, c :: cs, i, h => by
      by_cases hw : c.isWires = true
      · simp only [Layer.itemsFrom, hw, ite_true] at h; exact isBox_of_mem_itemsFrom h
      · simp only [Layer.itemsFrom, hw, Bool.false_eq_true, ite_false, List.mem_cons] at h
        rcases h with rfl | h
        · cases c with
          | box b => exact ⟨b, rfl⟩
          | plumbing p => exact absurd (isWires_plumbing p) hw
        · exact isBox_of_mem_itemsFrom h

  omit [DecidableEq S.Ob] in
  theorem items_whiskerLeft [P.Discrete] (X : Ty S) (l : Layer P) :
      (Layer.whiskerLeft X l).val.boxes_and_offsets = shiftItems X.length l.boxes_and_offsets := by
    by_cases hX : X.inside = []
    · rw [Layer.whiskerLeft_val_nil hX]
      simp [shiftItems, Ty.length, hX]
    · rw [Layer.boxes_and_offsets, Layer.whiskerLeft_inside hX, Layer.boxes_and_offsets]
      generalize l.inside = cs
      match cs with
      | [] => simp [Layer.whiskerLeftInside, Layer.itemsFrom, Layer.Component.wires,
          isWires_plumbing, shiftItems]
      | .box b :: cs =>
        show Layer.itemsFrom 0 (Layer.Component.wires X :: .box b :: cs) = _
        rw [itemsFrom_cons_wires (c := Layer.Component.wires X) (isWires_plumbing (P.id X)),
          Layer.Component.dom_wires,
          ← itemsFrom_add, Nat.zero_add]
      | .plumbing p :: cs =>
        show Layer.itemsFrom 0 (.plumbing (P.category.tensor (P.category.id X) ⟨p, rfl, rfl⟩).val
          :: cs) = _
        have hd : (Layer.Component.plumbing (P.category.tensor (P.category.id X) ⟨p, rfl, rfl⟩).val :
            Layer.Component P).dom.length = (Layer.Component.plumbing p : Layer.Component P).dom.length
              + X.length := by
          show (P.dom _).length = (P.dom p).length + X.length
          rw [Plumbing.dom_tensor]
          simp only [Ty.length, Ty.tensor_inside, List.length_append]
          exact Nat.add_comm _ _
        rw [itemsFrom_cons_wires (isWires_plumbing _), itemsFrom_cons_wires (isWires_plumbing _), hd,
          Nat.zero_add, Nat.zero_add, itemsFrom_add]

  omit [DecidableEq S.Ob] in
  theorem itemsFrom_whiskerRightInside [P.Discrete] (X : Ty S) :
      ∀ (n : Nat) (cs : List (Layer.Component P)),
        Layer.itemsFrom n (Layer.whiskerRightInside X cs) = Layer.itemsFrom n cs
    | n, [] => by
      simp [Layer.whiskerRightInside, Layer.itemsFrom, Layer.Component.wires, isWires_plumbing]
    | n, [.box b] => by
      simp only [Layer.whiskerRightInside, Layer.itemsFrom, Layer.Component.wires,
        isWires_plumbing, ite_true]
    | n, [.plumbing p] => by
      simp only [Layer.whiskerRightInside, Layer.itemsFrom, isWires_plumbing, ite_true]
    | n, c :: d :: cs => by
      have h1 : Layer.whiskerRightInside X (c :: d :: cs) =
          c :: Layer.whiskerRightInside X (d :: cs) := by cases c <;> rfl
      rw [h1]
      cases h : c.isWires
      · rw [itemsFrom_cons_item h, itemsFrom_cons_item h, itemsFrom_whiskerRightInside X _ (d :: cs)]
      · rw [itemsFrom_cons_wires h, itemsFrom_cons_wires h, itemsFrom_whiskerRightInside X _ (d :: cs)]

  omit [DecidableEq S.Ob] in
  theorem items_whiskerRight [P.Discrete] (l : Layer P) (X : Ty S) :
      (Layer.whiskerRight l X).val.boxes_and_offsets = l.boxes_and_offsets := by
    by_cases hX : X.inside = []
    · rw [Layer.whiskerRight_val_nil hX]
    · rw [Layer.boxes_and_offsets, Layer.whiskerRight_inside hX]
      exact itemsFrom_whiskerRightInside X 0 l.inside

  omit [DecidableEq S.Ob] in
  theorem itemList_tensor [P.Discrete] (f g : Diagram P) :
      (tensor f g).itemList = f.itemList ++ shiftItems f.cod.length g.itemList := by
    simp only [itemList, tensor_inside, List.flatMap_append, List.flatMap_map,
      items_whiskerRight, items_whiskerLeft]
    simp only [shiftItems, List.map_flatMap]

  omit [DecidableEq S.Ob] in
  theorem itemList_comp (f g : Diagram P) (h : f.cod = g.dom) :
      (comp f g h).itemList = f.itemList ++ g.itemList := List.flatMap_append

  omit [DecidableEq S.Ob] in
  theorem shiftItems_append (s : Nat) (I J : List (Item P)) :
      shiftItems s (I ++ J) = shiftItems s I ++ shiftItems s J := List.map_append

  /-! ### From boxes_and_offsets back to diagrams -/

  omit [DecidableEq S.Ob] in
  theorem isBox_of_mem_itemList [P.Discrete] {f : Diagram P} {i : Item P} (h : i ∈ f.itemList) :
      ∃ b, i.1 = .box b := by
    obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 h
    exact isBox_of_mem_itemsFrom hl

  omit [DecidableEq S.Ob] in
  /-- Decoding boxes_and_offsets that fit, one per layer, gives the same boxes_and_offsets back. -/
  theorem flatMap_decode?_go [P.Discrete] : ∀ {Y : Ty S} {I : List (Item P)} {ms : List (Layer P)},
      decode?.go Y I = some ms → Fits Y.inside I → (∀ i ∈ I, ∃ b, i.1 = .box b) →
        ms.flatMap Layer.boxes_and_offsets = I
    | _, [], ms, h, _, _ => by simp [decode?.go] at h; subst h; rfl
    | Y, (c, o) :: I, ms, h, ⟨hfit, _, hI⟩, hb => by
      simp only [decode?.go, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨l, hl, ms', hms', rfl⟩ := h
      obtain ⟨b, hcb⟩ := hb (c, o) (by simp)
      obtain rfl : c = .box b := hcb
      obtain ⟨-, hcod, -⟩ := Layer.decode_layer?_boundary hl
      have hitems := Layer.decode_layer?_items hl (by simp only [Ty.length] at hfit; omega)
      rw [List.flatMap_cons, hitems, List.singleton_append,
        flatMap_decode?_go hms' (by rw [hcod]; exact hI) (fun i hi => hb i (by simp [hi]))]

  /-- The staircases of a diagram have its boxes_and_offsets. -/
  theorem itemList_staircase [P.Discrete] (f : Diagram P) : f.staircase.itemList = f.itemList := by
    by_cases hs : f.isStaircase = true
    · rw [staircase_of_isStaircase hs]
    · obtain ⟨-, hgo, -⟩ := decode?_spec (to_staircases?_eq f)
      simp only [staircase, hs, Bool.false_eq_true, ite_false]
      exact flatMap_decode?_go hgo (fits_itemList f) (fun i hi => isBox_of_mem_itemList hi)

  /-- Diagrams on the same domain whose boxes_and_offsets are related by right
  interchangers are interchangeable. -/
  theorem equiv_of_moveItems [P.Discrete] {x y : Diagram P} (hd : x.dom = y.dom)
      (h : Relation.ReflTransGen MoveItems x.itemList y.itemList) : x ≈ y := by
    rw [← itemList_staircase x] at h
    obtain ⟨e, hxe, hes, hed, hei⟩ := lift_moveItems (staircase_isStaircase x) h
    have hdx := (boundary_of_equiv (equiv_staircase x)).1
    have hdy := (boundary_of_equiv (equiv_staircase y)).1
    have hey : e = y.staircase := eq_of_itemList hes (staircase_isStaircase y)
      (by rw [hed, ← hdx, hd, hdy]) (by rw [hei, itemList_staircase])
    subst hey
    exact Setoid.trans (equiv_staircase x) (Setoid.trans
      (equiv_of_eqvGen_move (Relation.EqvGen.reflTransGen_le_eqvGen (r := Move) _ _ hxe))
      (Setoid.symm (equiv_staircase y)))

  /-! ### Congruence

  Interchange is a congruence for composition and tensor: a right interchanger
  of the staircases of one side is one of the boxes_and_offsets of the composite, which are
  those of its sides, the second moved right by the codomain of the first in a
  tensor. -/

  omit [DecidableEq S.Ob] in
  theorem MoveItems.shift (s : Nat) {I J : List (Item P)} (h : MoveItems I J) :
      MoveItems (shiftItems s I) (shiftItems s J) := by
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    unfold moveItems at hk ⊢
    split at hk
    · rename_i c0 o0 c1 o1 rest hdrop
      split_ifs at hk with hc
      cases hk
      have hc' : o1 + s + c1.dom.length ≤ o0 + s := by omega
      simp only [shiftItems, ← List.map_drop, ← List.map_take]
      rw [hdrop]
      simp only [List.map_cons, hc', ite_true, List.map_append, Option.some.injEq,
        List.append_cancel_left_eq, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      omega
    · cases hk

  theorem MoveItems.of_move [P.Discrete] {x y : Diagram P} (h : Move x y) :
      MoveItems x.itemList y.itemList := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, moveAt?_itemList hk⟩

  theorem Move.cod_eq {x y : Diagram P} (h : Move x y) : y.cod = x.cod := by
    obtain ⟨k, hk⟩ := h
    exact (steps_boundary (moveAt?_mem_steps hk (lt_length_of_moveAt? hk))).2

  theorem equiv_of_itemList_eq [P.Discrete] {x y : Diagram P} (hd : x.dom = y.dom)
      (h : x.itemList = y.itemList) : x ≈ y :=
    equiv_of_moveItems hd (h ▸ .refl)

  /-- Interchange is a congruence for composition on the left. -/
  theorem comp_equiv_left [P.Discrete] {f f' g : Diagram P} (h : f ≈ f') (hf : f.cod = g.dom)
      (hf' : f'.cod = g.dom) : comp f g hf ≈ comp f' g hf' := by
    have hs : ∀ {x y : Diagram P}, Relation.EqvGen Move x y → ∀ (hx : x.cod = g.dom)
        (hy : y.cod = g.dom), comp x g hx ≈ comp y g hy := by
      intro x y hxy
      induction hxy with
      | rel x y hm =>
        intro hx hy
        refine equiv_of_moveItems hm.boundary.2.symm ?_
        rw [itemList_comp, itemList_comp]
        exact .single ((MoveItems.of_move hm).append_right _)
      | refl => intro _ _; exact Setoid.refl _
      | symm x y _ ih => intro hx hy; exact Setoid.symm (ih hy hx)
      | trans x y z hxy _ ih ih' =>
        intro hx hz
        have hy := (boundary_of_equiv (equiv_of_eqvGen_move hxy)).2.symm.trans hx
        exact Setoid.trans (ih hx hy) (ih' hy hz)
    have bf := boundary_of_equiv (equiv_staircase f)
    have bf' := boundary_of_equiv (equiv_staircase f')
    refine Setoid.trans (equiv_of_itemList_eq (y := comp f.staircase g (bf.2.symm.trans hf)) bf.1
      (by rw [itemList_comp, itemList_comp, itemList_staircase])) (Setoid.trans
        (hs (eqvGen_move h) _ (bf'.2.symm.trans hf')) (equiv_of_itemList_eq bf'.1.symm
          (by rw [itemList_comp, itemList_comp, itemList_staircase])))

  /-- Interchange is a congruence for composition on the right. -/
  theorem comp_equiv_right [P.Discrete] {f g g' : Diagram P} (h : g ≈ g') (hg : f.cod = g.dom)
      (hg' : f.cod = g'.dom) : comp f g hg ≈ comp f g' hg' := by
    have hs : ∀ {x y : Diagram P}, Relation.EqvGen Move x y → ∀ (hx : f.cod = x.dom)
        (hy : f.cod = y.dom), comp f x hx ≈ comp f y hy := by
      intro x y hxy
      induction hxy with
      | rel x y hm =>
        intro hx hy
        refine equiv_of_moveItems rfl ?_
        rw [itemList_comp, itemList_comp]
        exact .single ((MoveItems.of_move hm).append_left _)
      | refl => intro _ _; exact Setoid.refl _
      | symm x y _ ih => intro hx hy; exact Setoid.symm (ih hy hx)
      | trans x y z hxy _ ih ih' =>
        intro hx hz
        have hy := hx.trans (boundary_of_equiv (equiv_of_eqvGen_move hxy)).1
        exact Setoid.trans (ih hx hy) (ih' hy hz)
    have bg := boundary_of_equiv (equiv_staircase g)
    have bg' := boundary_of_equiv (equiv_staircase g')
    refine Setoid.trans (equiv_of_itemList_eq (y := comp f g.staircase (hg.trans bg.1)) rfl
      (by rw [itemList_comp, itemList_comp, itemList_staircase])) (Setoid.trans
        (hs (eqvGen_move h) _ (hg'.trans bg'.1)) (equiv_of_itemList_eq rfl
          (by rw [itemList_comp, itemList_comp, itemList_staircase])))

  /-- Interchange is a congruence for the tensor on the left. -/
  theorem tensor_equiv_left [P.Discrete] {f f' : Diagram P} (h : f ≈ f') (g : Diagram P) :
      tensor f g ≈ tensor f' g := by
    have hs : ∀ {x y : Diagram P}, Relation.EqvGen Move x y → tensor x g ≈ tensor y g := by
      intro x y hxy
      induction hxy with
      | rel x y hm =>
        refine equiv_of_moveItems (by rw [dom_tensor, dom_tensor, hm.boundary.2]) ?_
        rw [itemList_tensor, itemList_tensor, Move.cod_eq hm]
        exact .single ((MoveItems.of_move hm).append_right _)
      | refl => exact Setoid.refl _
      | symm _ _ _ ih => exact Setoid.symm ih
      | trans _ _ _ _ _ ih ih' => exact Setoid.trans ih ih'
    have bf := boundary_of_equiv (equiv_staircase f)
    have bf' := boundary_of_equiv (equiv_staircase f')
    refine Setoid.trans (equiv_of_itemList_eq (y := tensor f.staircase g)
      (by rw [dom_tensor, dom_tensor, bf.1])
      (by rw [itemList_tensor, itemList_tensor, itemList_staircase, bf.2])) (Setoid.trans
        (hs (eqvGen_move h)) (equiv_of_itemList_eq (by rw [dom_tensor, dom_tensor, bf'.1])
          (by rw [itemList_tensor, itemList_tensor, itemList_staircase, bf'.2])))

  /-- Interchange is a congruence for the tensor on the right. -/
  theorem tensor_equiv_right [P.Discrete] (f : Diagram P) {g g' : Diagram P} (h : g ≈ g') :
      tensor f g ≈ tensor f g' := by
    have hs : ∀ {x y : Diagram P}, Relation.EqvGen Move x y → tensor f x ≈ tensor f y := by
      intro x y hxy
      induction hxy with
      | rel x y hm =>
        refine equiv_of_moveItems (by rw [dom_tensor, dom_tensor, hm.boundary.2]) ?_
        rw [itemList_tensor, itemList_tensor]
        exact .single (((MoveItems.of_move hm).shift _).append_left _)
      | refl => exact Setoid.refl _
      | symm _ _ _ ih => exact Setoid.symm ih
      | trans _ _ _ _ _ ih ih' => exact Setoid.trans ih ih'
    have bg := boundary_of_equiv (equiv_staircase g)
    have bg' := boundary_of_equiv (equiv_staircase g')
    refine Setoid.trans (equiv_of_itemList_eq (y := tensor f g.staircase)
      (by rw [dom_tensor, dom_tensor, bg.1])
      (by rw [itemList_tensor, itemList_tensor, itemList_staircase])) (Setoid.trans
        (hs (eqvGen_move h)) (equiv_of_itemList_eq (by rw [dom_tensor, dom_tensor, bg'.1])
          (by rw [itemList_tensor, itemList_tensor, itemList_staircase])))

  theorem comp_congruence [P.Discrete] : (category (P := P)).comp_congruence := by
    intro A B C f f' g g' hf hg
    have h1 : f.val.cod = g.val.dom := f.property.2.trans g.property.1.symm
    have h1' : f'.val.cod = g.val.dom := f'.property.2.trans g.property.1.symm
    have h2 : f'.val.cod = g'.val.dom := f'.property.2.trans g'.property.1.symm
    exact Setoid.trans (comp_equiv_left hf h1 h1') (comp_equiv_right hg h1' h2)

  theorem tensor_congruence [P.Discrete] : (category (P := P)).tensor_congruence := by
    intro A B C D f f' g g' hf hg
    exact Setoid.trans (tensor_equiv_left hf g.val) (tensor_equiv_right f'.val hg)

  /-- The interchange law on diagrams: `(f @ g) >> (h @ k)` and
  `(f >> h) @ (g >> k)` are interchangeable. -/
  theorem comp_tensor_equiv [P.Discrete] (f g h k : Diagram P) (hfh : f.cod = h.dom)
      (hgk : g.cod = k.dom) :
      comp (tensor f g) (tensor h k) (by rw [cod_tensor, dom_tensor, hfh, hgk]) ≈
        tensor (comp f h hfh) (comp g k hgk) := by
    refine equiv_of_moveItems ?_ ?_
    · rfl
    have hs : Relation.ReflTransGen MoveItems (shiftItems f.cod.length g.itemList ++ h.itemList)
        (h.itemList ++ shiftItems h.cod.length g.itemList) := by
      have := slide g.itemList h.dom.inside h.itemList (fits_itemList h)
      rwa [foldItems_itemList, ← hfh] at this
    rw [itemList_comp, itemList_tensor, itemList_tensor, itemList_tensor, itemList_comp,
      itemList_comp, show (comp f h hfh).cod = h.cod from Cat.Arrow.cod_comp _ _ _,
      shiftItems_append]
    have := hs.lift (fun I => f.itemList ++ (I ++ shiftItems h.cod.length k.itemList))
      fun _ _ hm => (hm.append_right _).append_left _
    simpa only [List.append_assoc, Function.onFun] using this

  theorem bifunctoriality [P.Discrete] : (category (P := P)).bifunctoriality := by
    rintro A B C D U V ⟨f, rfl, rfl⟩ ⟨g, rfl, rfl⟩ ⟨h, hh, rfl⟩ ⟨k, hk, rfl⟩
    exact comp_tensor_equiv f g h k hh.symm hk.symm

  /-- The laws of a monoidal category, up to interchange, for discrete
  plumbing, which is strict. -/
  theorem laws [P.Discrete] : ABC.MonoidalCategory.Laws (category (P := P)) where
    unitality := unitality
    associativity := associativity
    comp_congruence := comp_congruence
    bifunctoriality := bifunctoriality
    tensor_unitality := tensor_unitality
    tensor_associativity := tensor_associativity
    tensor_unit := tensor_unit
    left_whiskering := left_whiskering
    right_whiskering := right_whiskering
    tensor_whiskering := tensor_whiskering
    tensor_congruence := tensor_congruence

  theorem model_laws [P.Discrete] : (model (P := P)).Laws := laws

end DisCoLean.Monoidal.Diagram
