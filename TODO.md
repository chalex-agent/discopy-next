> come up with a design of the merge, then start a new thread dedicated to the python rig merge, with the necessary information in context.

> Fold `NearSemiring` into the python rig merge. start implementing it (no PR yet)

> Go back to A: `Row` as the multiplicative view's objects

(daydream6728, 2026-12-07; design: https://ampcode.com/artifacts/python-rig-merge-design-fdeeb252-3567-47e0-8f4a-6ad14cdc1053)

- [ ] `abc.NearSemiring`, the bound of `RigCategory`'s objects, with `Nat` an instance and `RigCategory.one` read off it
- [ ] `python.additive.Ty`, a sum of rows, a `NearSemiring`
- [ ] `python.additive.Function` a `RigCategory`: `otimes`, `distributor`, one `reindex(phi, dom, cod, psi)` for all plumbing, `inverse` without `is_swap_of`
- [ ] `python.multiplicative.Function` the view on rows: `tensor` and `reindex` through `additive.Function.otimes` and `reindex`, type checking shared
- [ ] `kleisli.additive` keeps its one-type summands (its merge is out of scope)
- [ ] `Dims` an instance of `NearSemiring`, losing the four axioms it states
- [ ] ADR recording option A, the near-semiring bound and the positional tag
- [ ] changelog fragment, docs and tests; next-checks and the python cells of the property matrix
