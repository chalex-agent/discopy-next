`python.rig.Function` is the rig category of Python functions on sums of products,
`python.rig.Ty`: `@` is the product and `|` the sum, with `distributor` and one `reindex` for
all the plumbing. `python.multiplicative` re-exports it and `python.additive.Function` is its
additive view, `RigCategory.additive()`. A `RigCategory` is now a `MonoidalCategory` on its
product whose objects are an `abc.NearSemiring`, and `python.Ty` is no longer
`monoidal.List[type]`.
