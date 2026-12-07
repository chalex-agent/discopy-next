# Species are the coKleisli arrows of profunctors, lifted

## Context

[`2026-11-30-rigs-and-polynomial-functors.md`](2026-11-30-rigs-and-polynomial-functors.md)
put polynomial and analytic functors in `discopy.polynomial`, as the objects of a rig category
whose sum is `oplus` and whose Cauchy product is the `tensor`, with substitution a monoidal
product of its own. The grilling recorded in
[Poly and analytic functors](https://ampcode.com/artifacts/poly-and-analytic-functors-4fc7e008-c550-4fe7-af2e-969afbba79ea)
took them as arrows instead, after Fiore, Gambino, Hyland and Winskel, *The cartesian closed
bicategory of generalised species of structures*, doi:10.1112/jlms/jdm096 (FGHW): a generalised
species `A -> B` is a profunctor `PA -/-> B`, where `P` is the free symmetric monoidal
completion; substitution is composition in the Kleisli bicategory of `P` as a pseudo-comonad on
profunctors (their Theorem 4.3.1); and the sum of sorts is the product
(Theorem 5.1.2). `discopy.species` on `amp/species` implements species that way, with
substitution computed directly.

The next step of that plan, `Profunctor` as a `LinearCategory` with `Species` its coKleisli
category and terms of a `linear.closed` evaluated into it, does not fit the library
([Profunctors in DisCoPy](https://ampcode.com/artifacts/profunctors-in-discopy-7c4aa2bf-499f-4ef4-b41b-b651ed89b1e7)):

- `@` on lists of sorts is their disjoint union. Between discrete categories that is the
  biproduct of profunctors, not their tensor `A × B`, for which `LinearCategory` states its
  laxator, contraction and weakening.
- `ComonadCategory.digging` goes into `PPA`, sequences of sequences, which no list of
  discrete sorts describes.
- The exponential of FGHW's Theorem 5.2.2, `C^B = PBᵒᵖ × C`, is not discrete, and a
  `linear.Functor` requires a `LinearCategory` as its codomain.
- The plan called `+` the enrichment of species, but substitution distributes over it in one
  argument only.

daydream6728 ruled on 2026-12-07: "Go with lift as the comonad primitive instead of digging".

## Decision

- **Species are arrows.** A `Species` from a list of sorts to another is a 1-cell of FGHW, up
  to isomorphism. `>>` is substitution, and `@` is the disjoint union of sorts, the cartesian
  product, so `Species` is a `CartesianCategory` with natural `copy` and `discard`. Equality
  is on isomorphism classes, compared up to a degree for infinite species. FGHW's coherence
  isomorphisms are therefore equalities, and the laws of `abc` hold on the nose.
- **The sum is not an enrichment.** `+` adds parallel species, a sum of arrows as
  `2026-11-30-rigs-and-polynomial-functors.md` names it. However, only
  `f >> (g + h) == f >> g + f >> h` holds, so `Species` is not a `CMonCategory`. The Cauchy
  product is derived, `copy >> f @ g >> times`.
- **Profunctors carry the semantics.** A `Profunctor` goes between lists of discrete sorts and
  their bangs `!x`, and nothing is banged twice.
  - Its `@` is the disjoint union, a biproduct, so `Profunctor` is a `BiproductCategory`.
    Between unbanged lists it is `Matrix` over the natural numbers, up to isomorphism.
  - A profunctor `!a -/-> !b` is stored as the species of `b @ a` with no output, reading
    `(PB)ᵒᵖ` as `P(Bᵒᵖ) = PB` as FGHW §4.3 do. An unbanged end is its part of degree one,
    so every arrow is a lazy sum of `Monomial`s.
  - The tensor `A × B` of profunctors is not implemented.
- **The comonad is given by its lift.** `abc` gains `LiftCategory(Category)`, a category with
  a comonad in extension form, i.e. a coKleisli triple:

  ```python
  class LiftCategory[C0, C1](Category[C0, C1]):
      def lift(self: C1) -> C1: ...                  # f : !x -> y  to  f* : !x -> !y
      @classmethod
      def dereliction(cls, x: C0) -> C1: ...         # !x -> x
      @classmethod
      def banged(cls, x: C0) -> C0: ...              # !x
  ```

  Its laws are those of Manes, stated on arrows out of a bang alone:

  - `dereliction(x).lift() == id(banged(x))`;
  - `f.lift() >> dereliction(y) == f`;
  - `f.lift() >> g.lift() == (f.lift() >> g).lift()`.

  The bang of `f : x -> y` is derived as `(dereliction(x) >> f).lift()`, and the digging,
  `id(banged(x)).lift()`, is never formed. `Profunctor` is a `LiftCategory` and neither a
  `ComonadCategory` nor a `LinearCategory`. `Profunctor.lift` computes FGHW's `F^*` (their
  equation 10), and `Profunctor.then` computes the coend.
- **Species is the coKleisli category.** `Species` is the coKleisli category of `Profunctor`,
  built by a construction on any `LiftCategory`, parametrised by its category as `para` is:
  - an arrow `x -> y` is an arrow `!x -/-> y`;
  - the identity is the dereliction;
  - `f >> g` is `f.lift() >> g`.

  Its cartesian structure comes from the biproduct: a monomial over `a @ b` is a pair of
  monomials, which is FGHW's `P(A + B) ≃ PA × PB` (their Lemma 5.2.1) read as an equality.
  The copy is the dereliction followed by the copy of the biproduct.
- **2-cells and counts.** `SpeciesMap`, the 2-cells, are maps of `Profunctor`, not
  `cat.Transformation`s. `Species.count()` stays the only counting map, into
  `scalar.Exponential`.
- **One module.** `discopy.species` holds `Monomial`, `Profunctor`, `Species` and
  `SpeciesMap`. A polynomial functor is a species whose monomials have trivial groups, and
  there is no `discopy.polynomial`.
- **Fixed points live on Species.** `fix` is `Species.feedback`, Joyal's implicit species
  theorem as a partial Conway operator on the cartesian category of species, with its laws
  checked on guarded terms. It is not a rule of a term calculus.

## Consequences

- The closure of FGHW, with `curry`, `ev` and the calculus `linear.closed`, waits for sorts
  that are not discrete, since `PBᵒᵖ × C` is not a list of sorts. So does any
  `linear.Functor` into `Profunctor`. `abc.LinearCategory` and `abc.ComonadCategory` keep
  only their free instances.
- Every `ComonadCategory` has a lift, its derived promotion `digging(x) >> f.bang()`. Making
  `ComonadCategory` a `LiftCategory`, so that a `linear` diagram has a coKleisli category too,
  is left open.
- The substitution of `amp/species`, which fuses the lift and the coend, splits into
  `Profunctor.lift` and `Profunctor.then`. The doctest counts of the module, such as the
  Fubini numbers, check the split.
- What `2026-11-30-rigs-and-polynomial-functors.md` sends to `polynomial`, the coalgebras of
  `neural.datatype`, goes to `species`, and the orbits of `neural.signature` are its
  `Monomial`s.
- The permutations of `P(Bᵒᵖ)` act on the side opposite to those of `PB`. Storing both
  ends in one `Monomial` relies on `finset.Permutation` reading every permutation in one
  direction, which the tests of `lift` must pin down.

## Status

Accepted, 2026-12-07. `amp/species` carries it out.
