/-
Copyright (c) 2026 nightmare6728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: nightmare6728
-/
module

public import Mathlib.Data.List.Nodup

/-!
# Checks for Garside left normal forms

These finite-list definitions are independent of DisCoPy's typed wires and
permutation encoding. There is no quotient or braid-group implementation here.
Relating the checks to an abstract braid group is a separate proof obligation.
-/

@[expose] public section

namespace Braid

/-- Positions at which a permutation decreases, read on the right or left.
For left descents, compare the positions of consecutive values instead. -/
def descents (perm : List Nat) (left : Bool := false) : List Nat :=
  (List.range (perm.length - 1)).filter fun i =>
    if left then perm.idxOf i > perm.idxOf (i + 1)
    else perm[i]?.getD 0 > perm[i + 1]?.getD 0

/-- The finite checks for `Δ^power` followed by proper simple factors:
permutation factors of the given size, neither identity nor half twist,
with consecutive factors left-weighted. Zero or one strand has no twist. -/
def isLeftNormalForm (n : Nat) (power : Int) (factors : List (List Nat)) : Bool :=
  decide (2 ≤ n ∨ power = 0)
    && factors.all (fun p => decide (p.length = n ∧ p.Nodup)
      && p.all (· < n) && p != List.range n && p != (List.range n).reverse)
    && (factors.zip factors.tail).all (fun (a, b) =>
      (descents b true).all (fun i => (descents a).contains i))

end Braid
