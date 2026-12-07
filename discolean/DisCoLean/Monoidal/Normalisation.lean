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

/-- The orbit is complete, and so decides the relation. -/
theorem equiv_iff_mem_orbit {f g : Diagram P} : f ≈ g ↔ g.staircase ∈ orbit f := sorry

instance : DecidableRel (α := Diagram P) (· ≈ ·) :=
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
        match if canMove left d i then d.swapAt? i left else none with
        | some d' => if d' ∈ seen then [d'] else d' :: go fuel d' (i + 1) true (d' :: seen)
        | none => go fuel d (i + 1) moved seen
      else if moved then go fuel d 0 false seen else []

/-- Python's `normal_form` returns where no step repeats. -/
def normalisable (f : Diagram P) : Prop := (f :: normalize false f).Nodup

instance (f : Diagram P) : Decidable (normalisable f) :=
  inferInstanceAs (Decidable (List.Nodup _))

/-- The last reduct, bundled with its original boundary. -/
def normalForm (f : Diagram P) {_h : normalisable f} :
    CategoryTheory.ArrowBoundary.Hom (category (P := P)) f.dom f.cod :=
  ⟨(f :: normalize false f).getLast (by simp), sorry⟩

/-- Delpeuch and Vicary: on its domain, the normal form decides the
relation. Unproved here, also for diagrams that are not connected. -/
instance : Normalising (category (P := P)).toArrowBoundary where
  normalisable := normalisable
  normalForm := normalForm
  sound := sorry
  complete := sorry

end DisCoLean.Monoidal.Diagram
