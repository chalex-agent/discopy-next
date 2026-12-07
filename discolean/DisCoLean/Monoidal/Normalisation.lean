import DisCoLean.Monoidal.Model

namespace DisCoLean.Monoidal.Diagram

variable {S : Signature} {P : Plumbing S} [DecidableEq S.Ob]

/-- The finite interchange orbit, as in `InterchangeEquation.orbit`. -/
def orbit (f : Diagram P) : List (Diagram P) := sorry

theorem mem_orbit {f g : Diagram P} : g ∈ orbit f ↔ f ≈ g := sorry

instance [DecidableEq S.Box] : DecidableRel (α := Diagram P) (· ≈ ·) :=
  fun f g => decidable_of_iff (g ∈ orbit f) mem_orbit

/-- The right or left interchangers, in Python's reduction order. -/
def normalize (left : Bool := false) (f : Diagram P) : List (Diagram P) := sorry

/-- Python rejects a repeated string representation. Its successful domain
is a proof precondition, not an exception or an unchecked fallback. -/
def normalisable [Str (Diagram P)] (f : Diagram P) : Prop :=
  ((f :: normalize false f).map str).Nodup

/-- The last reduct, bundled with its original boundary. -/
def normalForm [Str (Diagram P)] (f : Diagram P) {_h : normalisable f} :
    CategoryTheory.ArrowBoundary.Hom (category (P := P)) f.dom f.cod :=
  ⟨(f :: normalize false f).getLast (by simp), sorry⟩

instance [Str (Diagram P)] : Normalising (category (P := P)).toArrowBoundary where
  normalisable := normalisable
  normalForm := normalForm
  sound := sorry
  complete := sorry

end DisCoLean.Monoidal.Diagram
