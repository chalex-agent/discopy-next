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

theorem Ty.ext_inside {X Y : Ty S} (h : X.inside = Y.inside) : X = Y :=
  Cat.Arrow.ext rfl h

@[simp] theorem Ty.ofList_inside (xs : List S.Ob) : (Ty.ofList xs).inside = xs := rfl
@[simp] theorem Ty.tensor_inside (X Y : Ty S) : (X.tensor Y).inside = X.inside ++ Y.inside := rfl
@[simp] theorem Ty.unit_inside : (Ty.unit : Ty S).inside = [] := rfl
@[simp] theorem Ty.ofList_self (X : Ty S) : Ty.ofList X.inside = X := Ty.ext_inside rfl

theorem Ty.tensor_assoc (X Y Z : Ty S) : (X.tensor Y).tensor Z = X.tensor (Y.tensor Z) :=
  Ty.ext_inside (by simp)
theorem Ty.unit_tensor (X : Ty S) : Ty.unit.tensor X = X := Ty.ext_inside (by simp)
theorem Ty.tensor_unit (X : Ty S) : X.tensor Ty.unit = X := Ty.ext_inside (by simp)

end DisCoLean.Monoidal
