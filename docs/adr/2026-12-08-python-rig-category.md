# The Python rig category

## Context

[Rigs and polynomial functors](2026-11-30-rigs-and-polynomial-functors.md) plans to merge
`python.additive` and `python.multiplicative` into one category of Python functions on sums of
products. The first design took the sum as the tensor of `RigCategory` and derived the product
as a view: the derived view broke the functors into Python functions, which read `@` on objects
as the sum, and deriving its structure needed classes copied by metaprogramming. The design of
the merge is the artifact [Rig category class
structure](https://ampcode.com/artifacts/rig-category-class-structure-b1c8e8cc-c01e-432f-9f9a-9997f0c4488c).

daydream6728 ruled on 2026-12-08, in [the thread of the
merge](https://ampcode.com/threads/T-fa2f5638-2c19-4af2-b652-d250f928802b), for the notation
agreed with toumix, "@ means multiplicative tensor by default and | is oplus", for a
`RigCategory` that extends `MonoidalCategory` with no "dirty metaprogramming hacks" and an
`additive` view defined in `abc`, for the names `oplus_swap` and `oplus_trace`, and to leave
`finset.Function`, `Dims` and `Nat` out of the rigs for now.

## Decision

- A `RigCategory` is a `MonoidalCategory` whose tensor `@` is the product, with the sum
  `oplus`, written `|`, its symmetry `oplus_swap` and the left `distributor` as arrows. It
  states the laws that relate the two products; the symmetric monoidal laws of the sum are
  those of `SymmetricCategory` on its additive view.
- The objects of a rig category are an `abc.NearSemiring`: a coloured monoid, `@` the product,
  with a second monoid, `|` the sum with unit `zero()`, over which the product distributes on
  the right and whose zero annihilates on both sides. These are the laws a rig category in
  normal form makes identities.
- `RigCategory.additive()` is `abc.Additive[C]`, a wrapper of an arrow, built like
  `op.Symmetric[C]`: its tensor is the sum, its swap `oplus_swap`, its objects `abc.Sums` of
  those of `C`. `AdditiveComarkov` adds `merge` and `AdditiveTraced` reads its trace as
  `oplus_trace`.
- `python.rig.Function` is the rig category of Python functions. Its objects `python.rig.Ty`
  are sums of rows, `Ty(int, str)` the one row int × str and `Ty(int) | Ty(str)` the sum
  int + str. It is closed, cartesian and traced on `@`, as `python.multiplicative.Function`
  was, with `merge` and `oplus_trace` on `|`.
- Every structural function is one `Function.reindex(phi, dom, cod, psi)`: a map of rows and,
  per row, a map of positions.
- A function on several rows takes its tag as its last positional argument and returns
  `(values, tag)`, a function on one row none, so that a function of either module is called
  as before.

## Consequences

- `python.multiplicative` re-exports `python.rig`, and `python.additive.Function` is
  `python.rig.Additive`, the additive view: its arrows wrap a rig function, in `inside`, and
  are called as before. `python.Ty` is no longer `monoidal.List[type]`: its `inside` is its
  list of rows, while `len` and slicing read its one row.
- `finset.Function`, `Dims` and `Nat` keep `@` as their sum and are not rig categories nor
  near-semirings until a follow-up gives them a product-first class.
- `kleisli.additive` keeps one Python type per summand until its own merge.
- `inverse` reads the bijections of a reindexing rather than a remembered swap: the inverse of
  any permutation of rows and values exists.
- The trace of the product iterates from the default values of the memory and raises
  `Divergence` when the iterates cycle, as the loop of `oplus_trace` does when it never exits.
  A fixed point that depends on its seed makes the trace neither dinatural nor iterable one
  factor at a time: `rig.Function` declares `trace_dinaturality_*`, `trace_iteration_*` and
  `joining` broken, see [next#1001](https://github.com/rel-int/discopy-next/issues/1001).
  The trace and currying laws are stated by object, see
  [Trace and curry by object](2026-12-08-trace-and-curry-by-object.md).
- The merge of the additive view forgets the tag and is natural, so the view is cocartesian.
  A `CocartesianCategory`, the naturality of merge and noise moved out of
  `BiproductCategory`, would be the parent of `AdditiveComarkov`; it is left to another pull
  request.

## Status

Accepted on 2026-12-08, carried out on the branch `amp/python-rig`.
