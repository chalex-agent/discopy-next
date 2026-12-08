> come up with a design of the merge, then start a new thread dedicated to the python rig merge, with the necessary information in context.

> Fold `NearSemiring` into the python rig merge. start implementing it (no PR yet)

> Go back to A: `Row` as the multiplicative view's objects

(daydream6728, 2026-12-07; design: https://ampcode.com/artifacts/python-rig-merge-design-fdeeb252-3567-47e0-8f4a-6ad14cdc1053)

- [x] `abc.NearSemiring`, the bound of `RigCategory`'s objects, with `Nat` an instance and `RigCategory.one` read off it
- [x] `python.additive.Ty`, a sum of rows, a `NearSemiring`
- [x] `python.additive.Function` a `RigCategory`: `otimes`, `distributor`, one `reindex(phi, dom, cod, psi)` for all plumbing, `inverse` without `is_swap_of`
- [x] `python.multiplicative.Function` the view on rows: `tensor` and `reindex` through `additive.Function.otimes` and `reindex`, type checking shared
- [x] `kleisli.additive` keeps its one-type summands (its merge is out of scope)
- [x] `Dims` an instance of `NearSemiring`, losing the four axioms it states
- [x] ADR recording option A, the near-semiring bound and the positional tag
- [x] changelog fragment, docs and tests; next-checks and the python cells of the property matrix
- [x] derive the multiplicative view of a rig, its objects included, with the structure of the product given by a fragment (daydream6728: "Implement all of this")
- [ ] enrol `python.additive.Function` in the property matrix: a strategy of tabled functions, with a trace that terminates on what it draws
- [ ] ask whether `Nat` is a `NearSemiring` at every level: it adds 172 cells to the matrix, four per level's `Nat`
