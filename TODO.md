> 1. rename to axiom_matrix
> 4. jump to fixing

- [ ] Rename `Testable.matrix` to `Testable.axiom_matrix` across the repo (no alias)
- [ ] Fix `biproduct.Functor.__call__` codomain dispatch for non-`BiproductCategory` codomains
- [ ] Fix `biproduct.Paths` equality, casting, multiplication, and unhashable box `data` in `Equation` / `to_paths()`
- [ ] Add `strategy` overrides on `biproduct` and `feedback.biproduct` plumbing boxes (`Matrix`, `Copy`, `Discard`, `Merge`, `Noise`)
- [ ] Add regression tests, changelog fragment, and verify tests and linters pass
