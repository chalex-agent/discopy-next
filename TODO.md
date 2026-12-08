> come up with a design of the merge, then start a new thread dedicated to the python rig merge, with the necessary information in context.

> Fold `NearSemiring` into the python rig merge. start implementing it (no PR yet)

> Go back to A: `Row` as the multiplicative view's objects

> Implement all of this, commit and push on this branch but don't open a PR just yet

> Go ahead with the `oplus_` names and finset/Dims/Nat dropped as rigs for now

(daydream6728, 2026-12-07 to 2026-12-08; design: https://ampcode.com/artifacts/rig-category-class-structure-b1c8e8cc-c01e-432f-9f9a-9997f0c4488c)

- [x] `abc.NearSemiring`, `@` the product and `|` the sum, the bound of `RigCategory`'s objects
- [x] `abc.RigCategory` a `MonoidalCategory` on its product, with `oplus`, `oplus_swap`, `distributor` and the laws relating the two products
- [x] `abc.Additive[C]`, the additive view built like `op.Symmetric[C]`, with `AdditiveComarkov` and `AdditiveTraced`
- [x] `python.rig.Function` on sums of rows `python.rig.Ty`: one `reindex(phi, dom, cod, psi)` for all plumbing, `inverse` without `is_swap_of`
- [x] `python.multiplicative` re-exports it, `python.additive.Function` is its additive view
- [x] `kleisli.additive` keeps its one-type summands (its merge is out of scope)
- [x] ADR and changelog fragment, docs and tests
- [ ] next-checks, notebooks and the python cells of the property matrix, with `origin/main` merged in
- [ ] enrol `python.rig.Function` in the property matrix: a strategy of tabled functions, with a trace that terminates on what it draws
- [ ] follow-up issue: give `finset.Function`, `Dims` and `Nat` product-first rig classes
