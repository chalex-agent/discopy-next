> have a look at #740 and #763 and let me know what can we hope to extract  and generalize as part of discopy, not just discopy.neural, specifically on the matter of datatypes. shopping list:
> - Rig, Ring, RigCategrory, RingCategory
> - PolynomialFunctor, AnalyticFunctor
> - re-express discopy.neural.datatype using the features above, porting the general properties and operations into the abstract constructions above
> - bonus: suggest other discopy features that could be consolidated by making use of the new items
> planify this refactor
>
> [after the plan https://ampcode.com/artifacts/plan-rigs-rig-categories-and-polynomial-functors-out-of-pr-7-7255a542-3821-4190-8ccb-a6fc03f81124 and the ADR were discussed]
>
> run phase 0a and 1 in a single PR off main. and let's wait until phase 4 for 0b. rename `discopy.rig` to `discopy.scalar` which defines the strongest implemented algebraic structures for each scalar type.

- [x] ADR docs/adr/2026-11-30-rigs-and-polynomial-functors.md, with discopy.scalar
- [x] abc.CMonCategory, AbCategory, Rig, Ring, with their axioms
- [x] discopy.scalar: the strongest implemented structure for each scalar type
- [x] Matrix and Tensor enrolled as CMonCategory (not cat.Arrow); oplus written | on Matrix and Dims; hopf direct_sum renamed oplus; CQ.__add__ removed
- [x] python.reindex: the plumbing of python.additive and python.multiplicative as reindexings, no behaviour change
- [x] discopy.polynomial.Polynomial I: monomials, + * compose derivative, constructors, terms, untied Algebra
- [WIP] @T-8b7f6b9f-2026-12-01 16:46 ABC.lean regenerated, changelog fragments, next-checks
