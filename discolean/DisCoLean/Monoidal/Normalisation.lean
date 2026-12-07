import Mathlib.Data.Nat.Factorial.Basic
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
the orbit; that it suffices is a proof stub. Locations, and so `place`,
are not modelled.
-/

namespace DisCoLean.Monoidal.Diagram

variable {S : Signature} {P : Plumbing S} [DecidableEq S.Ob] [DecidableEq S.Box]

/-- The number of items, i.e. of layers of the staircases. -/
def itemCount (f : Diagram P) : Nat := (f.inside.map (·.items.length)).sum

/-- An orbit is at most the orders of the items times their offsets. -/
def orbitBound (f : Diagram P) : Nat :=
  let width := f.dom.length + (f.inside.map fun l => l.dom.length + l.cod.length).sum
  (itemCount f).factorial * (width + 1) ^ itemCount f

/-- `InterchangeEquation.orbit`, from the staircases of a diagram. -/
def orbit (f : Diagram P) : List (Diagram P) := go (orbitBound f) [f.staircase] 0
where
  go : Nat → List (Diagram P) → Nat → List (Diagram P)
    | 0, result, _ => result
    | fuel + 1, result, position => match result[position]? with
      | none => result
      | some current => go fuel
          (result ++ ((steps current).filter (· ∉ result)).eraseDups) (position + 1)

/-- The fuel suffices: the orbit is closed under steps. Its bound counts
the orders of the items and their offsets; that it is reached is unproved. -/
theorem orbit_closed {f x y : Diagram P} (hx : x ∈ orbit f) (hy : y ∈ steps x) :
    y ∈ orbit f := sorry

theorem orbit_go_mem {x : Diagram P} :
    ∀ (fuel : Nat) (result : List (Diagram P)) (position : Nat),
    x ∈ result → x ∈ orbit.go fuel result position
  | 0, _, _, h => by simpa [orbit.go] using h
  | fuel + 1, result, position, h => by
    simp only [orbit.go]
    split
    · exact h
    · exact orbit_go_mem fuel _ _ (List.mem_append_left _ h)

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
      refine orbit_go_equiv fuel _ _ fun x hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact h x hx
      · have hstep := (List.mem_filter.1 (List.mem_eraseDups.1 hx)).1
        exact Setoid.trans (h _ (List.mem_of_getElem? hcurrent))
          (show current ≈ x from Relation.EqvGen.rel _ _ hstep)

theorem orbit_equiv {f x : Diagram P} (h : x ∈ orbit f) : f ≈ x :=
  orbit_go_equiv _ _ _ (fun y hy => by
    rw [List.mem_singleton.1 hy]; exact equiv_staircase f) x h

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
  first ++ go ((orbitBound f + 2) * (itemCount f + 2)) f.staircase 0 false (f :: first)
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

/-- Delpeuch and Vicary, for boundary-connected diagrams: interchangeable
diagrams have the same normal form. Here it is stated wherever no step
repeats, which Python checked on every staircase of up to three boxes;
it is not proved. -/
theorem lastReduct_eq_of_equiv {f g : Diagram P} (hf : normalisable f)
    (hg : normalisable g) (h : f ≈ g) : lastReduct f = lastReduct g := sorry

/-- On its domain, the normal form decides the relation. -/
instance : Normalising (category (P := P)).toArrowBoundary where
  normalisable := normalisable
  normalForm := normalForm
  sound f _ := lastReduct_equiv f
  complete f g hf hg := ⟨lastReduct_eq_of_equiv hf hg, fun h =>
    Setoid.trans (Setoid.symm (lastReduct_equiv f))
      (show lastReduct f ≈ g from (show lastReduct f = lastReduct g from h) ▸
        lastReduct_equiv g)⟩

end DisCoLean.Monoidal.Diagram
