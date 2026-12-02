> Review round 4, daydream6728 on c828a1b8 (verbatim):
>
> > - fully annotate all declarations in ABC with the right signatures, using discopy.testable
> > - changed my mind, let's generate the additive and multiplicative classes by deriving it from the expanded definitions with all structure. every rig category must be also monoidal. according to the candidate data structures of discopy which could be made rig categories, what would be the right default monoidal product?
>
> > Yes, ⊕ as the default, restructure RigCategory and annotate it

- [x] RigCategory(SymmetricCategory): @ is the sum, otimes the product, additive() the class, multiplicative() a generated view
- [x] every declaration of RigCategory annotated with discopy.testable: rules for otimes and the distributor, laws of the product
- [x] finset: Function and Permutation as rig categories without Product and Map
- [WIP] @T-8b7f6b9f-2026-12-02 17:48 ADR, changelog, ABC.lean, next-checks
