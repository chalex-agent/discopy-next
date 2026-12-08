`python.additive.Function` is the rig category of Python functions on sums of rows,
`python.additive.Ty`, with `otimes`, `distributor` and one `reindex` for all the plumbing, and
`python.multiplicative` its derived view: `RigCategory.multiplicative()` derives the view of a
rig, its objects included, and takes the structure of the product from a fragment class it
decorates, so that a functor into it reads `@` on objects as the product. The objects of a
`RigCategory` are an `abc.NearSemiring`, and `python.Ty` is no longer `monoidal.List[type]`.
