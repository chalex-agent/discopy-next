# Python functions on sums of rows

## Context

[Rigs and polynomial functors](2026-11-30-rigs-and-polynomial-functors.md) plans to merge
`python.additive` and `python.multiplicative` into "the two views of one `python.Function` on
sums of products", whose multiplicative view is the generic `RigCategory.multiplicative()`: the
same objects, with their `@` the sum. That view breaks the functors into Python functions, the
main use of `python.Function`: a functor sends `x @ y` to the `@` of its images, the sum, and
`f @ g` to the `tensor` of the view, the product, so the image of a diagram does not compose.
`finset.Function`'s view already fails this way, `Nat(6) != Nat(9)` on `F(f @ f)` with `F(x)`
of size three. The design of the merge is the artifact
[Python rig merge design](https://ampcode.com/artifacts/python-rig-merge-design-fdeeb252-3567-47e0-8f4a-6ad14cdc1053).

daydream6728 ruled on 2026-12-07, in [the thread of the
merge](https://ampcode.com/threads/T-fa2f5638-2c19-4af2-b652-d250f928802b), first for the
notation the superclasses induce, `@` the class's tensor and the product `otimes` with no
operator; then that the objects of a rig category are a near-semiring rather than a coloured
monoid, folded into this merge; then "Go back to A: `Row` as the multiplicative view's
objects".

## Decision

- The objects of a `RigCategory` are an `abc.NearSemiring`: a coloured monoid, its `@` the
  sum, with a second monoid `otimes` with unit `one()` that distributes over the sum on the
  right and that the zero annihilates on both sides. These are the laws a rig category in
  normal form makes identities: the left distributor and the symmetry of the sum stay arrows,
  so the sum need not commute nor the product distribute on the left. `RigCategory.one()` is
  the `one()` of its objects.
- `python.additive.Function` is the rig category of Python functions. Its objects are
  `additive.Ty`, sums of rows, a row being a `python.Ty`, i.e. a product of Python types.
- Its multiplicative view is `python.multiplicative.Function`, the full subcategory on the sums
  of one row, with the rows themselves as objects: `@` on a row is the product, so `python.Ty`
  and every functor into `python.Function` keep their meaning. An arrow moves between the two
  by `view`, which wraps or unwraps its row; `additive.Ty.cast` refuses a row.
- A function on several rows takes its tag as its last positional argument, a function on one
  row none, so that a function of either module is called as before.
- Every structural function is one `additive.Function.reindex(phi, dom, cod, psi)`; the
  multiplicative `tensor` is the `otimes` of the rig, seen through `view`.

## Consequences

- This supersedes, for `python` alone, the generic multiplicative view the rigs record plans:
  `python.additive.Function.multiplicative()` is `python.multiplicative.Function`, not a
  derived subclass. The functors into `finset.Function`'s derived view still fail on a tensor
  of objects.
- The tag is positional where the rigs record has it by keyword, so a lambda taking
  `(obj, tag)` or `(obj, n=0)` keeps working. A function on one row no longer takes a tag
  `0`: a caller that does not know how many rows the domain has passes `dom.join(values, tag)`.
- A composite hands each result to the next function by `as_arguments`, its values then its
  tag, so that a row of several values passes through a composite.
- `kleisli.additive` keeps one Python type per summand until its own merge, with its own
  `arguments`.
- `additive.Function.inverse` reads the bijections of a reindexing, not a remembered swap: the
  inverse of any permutation of rows and values exists.

## Status

Accepted on 2026-12-07.
