> How could we implement Poly, the category of endofunctors in discopy? Can we implement it generically as Poly[C] on a category C (clap/hypergraph style parametrization), or do we have to define one for each level of the discopy hierarchy (like para)? Does the structure of Poly[C] depend on whether C: SymmetricCategory or C: CompactCategory, etc...? C would need to be a diagram as well too in order to get a definition of functor as D.Functor. What about analytic functors? What would be a good way to encode them? How do they relate to Poly? Can we describe analytic functors as a subclass of Poly that interprets the trace as Joyal's implicit species theorem?
>
> [...grilling session, recorded in https://ampcode.com/artifacts/poly-and-analytic-functors-4fc7e008-c550-4fe7-af2e-969afbba79ea ...]
>
> wait, let's work in a single PR, no slices
>
> yes, let's go past the thousand-line limit for this one time, we can always split later. start the implementation.

- [x] `scalar`: `Polynomial[R]`, `Series[R]` and `Exponential[R]` (Hurwitz) over `R: Scalar`, monomials as sorted (name, power) tuples
- [x] `abc`: `CartesianCategory(MarkovCategory)` with the naturality of copy and discard
- [x] `species`: `Monomial` (output sort, exponent, stabiliser), lazy memoised `Species` with substitution through the lift, `+`, copy, discard, `derivative`, `count`, evaluation on finite sets
- [ ] `abc.LiftCategory` with Manes' laws; `species`: `Profunctor` as a `BiproductCategory` and `LiftCategory`, `Species` as its coKleisli category, `then` split into `lift` and the coend (2026-12-07 ADR)
- [ ] `species`: `SpeciesMap`, 2-cells as orbit maps with cosets
- [ ] File an issue for `linear.closed` and the closure, deferred until sorts need not be discrete (2026-12-07 ADR)
- [ ] `Species.feedback`: Joyal's hypotheses checked from degrees 0 and 1, fixed-point iteration, Conway laws on guarded terms
- [ ] Docs and a changelog fragment
- [WIP] @T-01a25096-d1e5-773e-b115-81af4c75b55f-2026-12-07 13:21 ADR: species are the coKleisli arrows of profunctors, with `lift` as the comonad primitive, superseding the polynomial part of the rigs ADR
