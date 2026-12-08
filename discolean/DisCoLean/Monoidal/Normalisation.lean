import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.BigOperators.Group.List.Basic
import DisCoLean.Monoidal.Model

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
applies (`lastReduct_irreducible`). Locations, and so `place`, are not
modelled.
-/

namespace DisCoLean.Monoidal.Diagram

variable {S : Signature} {P : Plumbing S} [DecidableEq S.Ob] [DecidableEq S.Box]

/-- The number of items, i.e. of layers of the staircases. -/
def itemCount (f : Diagram P) : Nat := (f.inside.map (·.items.length)).sum

/-- An orbit is at most the orders of the items times their offsets. -/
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
from `s.dom` whose items are those of `s` in some order, each at an offset of
at most the width of `s`. With discrete plumbing a staircase is determined by
its items, so there are at most `orbitBound s` of them, and the search, which
visits a new diagram at each turn, closes before its fuel runs out. -/

/-- The items of a diagram, layer after layer. -/
def itemList (g : Diagram P) : List (Layer.Component P × Nat) := g.inside.flatMap Layer.items

omit [DecidableEq S.Ob] [DecidableEq S.Box] in
theorem items_of_isStaircase {g : Diagram P} (h : g.isStaircase = true) :
    ∀ l ∈ g.inside, ∃ i, l.items = [i] := by
  intro l hl
  simp only [isStaircase, List.all_eq_true, beq_iff_eq] at h
  exact List.length_eq_one_iff.1 (h l hl)

omit [DecidableEq S.Ob] [DecidableEq S.Box] in
/-- Layers of one item each are the decoding of their items. -/
theorem go_flatMap_items [P.Discrete] : ∀ {X : Ty S} {ls : List (Layer P)},
    Cat.Composable (Layer.graph P) X ls → (∀ l ∈ ls, ∃ i, l.items = [i]) →
    decode?.go X (ls.flatMap Layer.items) = some ls
  | _, [], _, _ => rfl
  | X, l :: ls, ⟨hX, h⟩, hi => by
    obtain ⟨⟨c, o⟩, hl⟩ := hi l (by simp)
    have hX : l.dom = X := hX
    subst hX
    rw [List.flatMap_cons, hl]
    simp only [List.singleton_append, decode?.go, Layer.decode?_self hl, Option.bind_eq_bind,
      Option.bind_some, go_flatMap_items h (fun m hm => hi m (by simp [hm])), Option.pure_def]

omit [DecidableEq S.Ob] [DecidableEq S.Box] in
/-- With discrete plumbing, a staircase is its domain and its items. -/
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
    Cat.Composable (Layer.graph P) X ls → (∀ l ∈ ls, ∃ i, l.items = [i]) →
    ∀ i ∈ ls.flatMap Layer.items,
      i.2 ≤ X.length + ((ls.flatMap Layer.items).map (·.1.cod.length)).sum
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
/-- The codomains of the items fit in those of their layers. -/
theorem sum_cod_le : ∀ {ls : List (Layer P)}, (∀ l ∈ ls, ∃ i, l.items = [i]) →
    ((ls.flatMap Layer.items).map (·.1.cod.length)).sum ≤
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
/-- A step of a staircase reorders its items. -/
theorem itemList_perm_of_steps [P.Discrete] {x y : Diagram P} (hx : x.isStaircase = true)
    (h : y ∈ steps x) : (y.itemList.map (·.1)).Perm (x.itemList.map (·.1)) := by
  have hy := steps_isStaircase h
  unfold steps at h
  rw [ite_eq_left hx] at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
  obtain ⟨k, -, left, -, hg'⟩ := h
  obtain ⟨l0, l1, m0, m1, c0, c1, off0, off1, o0, o1, -, hfin, hgin, h0, h1, hi0, hi1, -⟩ :=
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

/-- Every list of items: the components of `L` in some order, at offsets of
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
domain, with its items in some order. -/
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
/-- There are at most `orbitBound s` of them. -/
theorem length_le_orbitBound [P.Discrete] {s : Diagram P} (hss : s.isStaircase = true)
    {r : List (Diagram P)} (hnd : r.Nodup) (hgood : ∀ g ∈ r, Reachable s g) :
    r.length ≤ orbitBound s := by
  have hs := items_of_isStaircase hss
  have hsub : r.map itemList ⊆ candidates (s.itemList.map (·.1))
      (s.dom.length + (s.inside.map fun l => l.dom.length + l.cod.length).sum) := by
    intro I hI
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hI
    obtain ⟨hgs, hgd, hgp⟩ := hgood g hg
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
      · have : y = x.toStaircases := by simpa [steps, hx] using hxy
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
  | l0 :: l1 :: _ => match l0.items, l1.items with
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
def normalForm (f : Diagram P) {_h : normalisable f} :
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

/-- Delpeuch and Vicary: an interchange class has at most one staircase
where no right interchanger applies. Python agrees on every class of
staircases of up to four boxes from a test alphabet of six generators;
it is not proved. -/
theorem irreducible_unique [P.Discrete] {n m : Diagram P} (hn : Irreducible n)
    (hm : Irreducible m) (h : n ≈ m) : n = m := sorry

/-- Interchangeable diagrams have the same normal form, wherever no step
repeats. -/
theorem lastReduct_eq_of_equiv [P.Discrete] {f g : Diagram P} (hf : normalisable f)
    (hg : normalisable g) (h : f ≈ g) : lastReduct f = lastReduct g :=
  irreducible_unique (lastReduct_irreducible hf) (lastReduct_irreducible hg)
    (Setoid.trans (lastReduct_equiv f) (Setoid.trans h (Setoid.symm (lastReduct_equiv g))))

/-- On its domain, the normal form decides the relation. -/
instance [P.Discrete] : Normalising (category (P := P)).toArrowBoundary where
  normalisable := normalisable
  normalForm := normalForm
  sound f _ := lastReduct_equiv f
  complete f g hf hg := ⟨lastReduct_eq_of_equiv hf hg, fun h =>
    Setoid.trans (Setoid.symm (lastReduct_equiv f))
      (show lastReduct f ≈ g from (show lastReduct f = lastReduct g from h) ▸
        lastReduct_equiv g)⟩

end DisCoLean.Monoidal.Diagram
