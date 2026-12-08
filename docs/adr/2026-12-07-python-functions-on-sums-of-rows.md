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
objects". Asked whether a rig category could be defined once with its two views extracted, they
ruled for the rig on the additive class with the multiplicative fragment imported as extra
structure, "an architecture that doesnt repeat anything", and to implement it.

## Decision

- The objects of a `RigCategory` are an `abc.NearSemiring`: a coloured monoid, its `@` the
  sum, with a second monoid `otimes` with unit `one()` that distributes over the sum on the
  right and that the zero annihilates on both sides. These are the laws a rig category in
  normal form makes identities: the left distributor and the symmetry of the sum stay arrows,
  so the sum need not commute nor the product distribute on the left. `RigCategory.one()` is
  the `one()` of its objects.
- A rig category is defined once, on its additive class, and both of its views are derived:
  the class itself is the sum's, and `RigCategory.multiplicative()` is a subclass whose
  `tensor` is `otimes` and whose objects are `NearSemiring.multiplicative()`, the objects with
  `otimes` as `@`, `one()` as unit and a constructor that multiplies its generators. A functor
  into the view reads the tensor of objects as their product. The structure beyond a monoidal
  category of the view is a *fragment*, a class of methods that decorates itself with
  `multiplicative`, whose name and module the view takes. The view copies the methods of the
  classes of the rig rather than subclassing it, leaving out the structure of the sum, so that
  `issubclass` tells what it has: a rig with no fragment, e.g. `finset.Function`, has a view
  that is only a monoidal category, and the view of `python` is the closed cartesian traced
  category its fragment says.
- `python.additive.Function` is the rig category of Python functions. Its objects are
  `additive.Ty`, sums of rows, a row being a `python.function.Ty`, i.e. a list of Python types.
- `python.multiplicative` is only the two fragments of its view: `Ty`, the positions of a sum of
  one row, so that `python.Ty(int, str)` is int × str with length two, and `Function`, the swap,
  copy, exponentials and fixed point of the product. Everything else, the call, the arguments,
  the tensor and the plumbing, is the rig's.
- A function on several rows takes its tag as its last positional argument, a function on one
  row none, so that a function of either module is called as before.
- Every structural function of either view is one `additive.Function.reindex(phi, dom, cod,
  psi)`, the swap and copy of the product included, on sums of any number of rows.

## Consequences

- The objects of a view are not those of its rig: they differ in their class, and an arrow or
  an object moves between the two by `view`, a copy of another class. `python.Ty` is no longer
  `monoidal.List[type]`: its `inside` is its one row, and `len` and slicing read the row.
- `ty` reads a decorated fragment as the view's class, without the rig it extends.
- The classes of a rig call their bases by name, never by a bare `super()`, which a copied
  method cannot resolve: `finset.Permutation` does so now. An arrow of the view is not an
  instance of the rig, and `view` moves it between the two.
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
