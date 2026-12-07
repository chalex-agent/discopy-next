import DisCoLean.Monoidal.Signature

namespace DisCoLean.Monoidal

variable {S : Signature}

abbrev Wire.graph (S : Signature) : Cat.Graph := ⟨Unit, S.Ob, fun _ => (), fun _ => ()⟩

/-- Types are paths, i.e. arrows of the object category, even when its
region object is the singleton. Their equality is literal equality. -/
def Ty (S : Signature) := Cat.Arrow (Wire.graph S)

namespace Ty

theorem composable (xs : List S.Ob) : Cat.Composable (Wire.graph S) () xs := by
  induction xs with
  | nil => trivial
  | cons _ _ ih => exact ⟨rfl, ih⟩

def ofList (xs : List S.Ob) : Ty S := ⟨(), xs, composable xs⟩

instance [DecidableEq S.Ob] : DecidableEq (Ty S) :=
  inferInstanceAs (DecidableEq (Cat.Arrow (Wire.graph S)))

instance category : ABC.Category Unit (Ty S) :=
  inferInstanceAs (ABC.Category Unit (Cat.Arrow (Wire.graph S)))

def tensor (X Y : Ty S) : Ty S := ofList (X.inside ++ Y.inside)
def unit : Ty S := ofList []
def length (X : Ty S) : Nat := X.inside.length

/-- Python's shortlex order on types. -/
instance [LT S.Ob] : LT (Ty S) := ⟨fun X Y =>
  X.length < Y.length ∨ X.length = Y.length ∧ List.Lex (· < ·) X.inside Y.inside⟩

end Ty
end DisCoLean.Monoidal
