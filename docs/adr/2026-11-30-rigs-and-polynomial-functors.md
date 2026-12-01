# Rigs, rig categories and polynomial functors

## Context

[#740](https://github.com/rel-int/discopy-next/pull/740) adds `neural.datatype` and
`neural.machine`, which import no tensor framework: a `Datatype` is a polynomial endofunctor
given as a list of constructor boxes, its terms are the free monad on it, and an `Algebra` is a
dict of images. They have to be written that way because the library has no ⊕ on objects. The
laws of one already exist on `main`, in `neural.network.Dims`, the free rig on shapes:
`product_unitality`, `product_associativity`, `absorption` and `distributivity_right` hold on
the nose, and `distributivity_left` holds up to a permutation of the legs.
`matrix.Matrix` asks its dtype to be a rig in its docstring alone.

The library also implements several rig categories as two classes, one for each product:
`python.additive` and `python.multiplicative`, `kleisli.additive` and `kleisli.multiplicative`,
and `matrix.Matrix` (direct sum) beside `tensor.Tensor` (Kronecker product), which subclasses
it and changes what `tensor` means.

daydream6728 asked on 2026-11-30 to extract rigs, rings, rig and ring categories, polynomial
and analytic functors into the library and to re-express `neural.datatype` with them. On the
same day, the sums of arrows were ruled out of scope: "don't call it EDiagram, that would be
lattice enrichment, not CMon-enrichment, which is what Sum is currently. this is a job for
another day". daydream6728 then ruled that a rig category is given by its two monoidal
categories, each with a single product, combined a posteriori, and that their sharing is stated
by type annotations, and that the module of scalars is `discopy.scalar`, defining "the
strongest implemented algebraic structures for each scalar type". The plan is
[Plan: rigs, rig categories and polynomial functors](https://ampcode.com/artifacts/plan-rigs-rig-categories-and-polynomial-functors-out-of-pr-7-7255a542-3821-4190-8ccb-a6fc03f81124).

## Decision

- `abc` gains `CMonCategory`, whose homs are commutative monoids under the existing `+` and
  `zero`. `Rig` is its one-object case, as `Group` is the one-object `Groupoid`:
  `Rig(CMonCategory, Monoid)`, and `Ring(Rig)` adds negatives. There is no Ab-enriched class
  of many objects: the name reads as an abelian category, and no category here needs
  negatives yet (toumix, 2026-11-30).
- A rig category is two monoidal categories on the same objects and arrows, each defined on a
  single product, as every category of the hierarchy is, and combined afterwards:

  ```python
  class RigCategory[C0, C1](Category[C0, C1]):
      @classmethod
      @abstractmethod
      def additive(cls) -> type[SymmetricCategory[C0, C1]]: ...

      @classmethod
      @abstractmethod
      def multiplicative(cls) -> type[MonoidalCategory[C0, C1]]: ...
  ```

  The shared `C0` and `C1` are the whole of the sharing condition. The two views are subclasses
  of one arrow class that differ in their product alone, so an arrow moves from one view to the
  other by its class. `RigCategory` adds no operator and no method of its own besides its
  coherence maps and its laws: `@` is the `tensor` of whichever view is in hand.
- The multiplicative view is a `MonoidalCategory`, which `abc` reads as strict premonoidal
  unless it declares `bifunctoriality`. This admits rig categories whose ⊗ fails to interchange,
  `Network` among them.
- An object is kept as a sum of products in normal form. The right distributor
  \((x \oplus y) \otimes z \to x \otimes z \oplus y \otimes z\) is an identity. The left
  distributor is a permutation, the `Distributor` generator, as on `Dims`. The axioms of `Dims`
  move up to `RigCategory`, together with the annihilators, the naturality of the distributors
  and the Laplaza conditions that a strategy can draw.
- There is no `RingCategory`: the term has no standard definition (toumix, 2026-11-30), and its
  only examples, Mat(R) and `Tensor`, are rig categories whose additive view is a biproduct and
  whose homs are abelian groups. A rig category
  whose additive view has a copy and a merge states `sum_biproduct`: the `+` of two arrows is
  the copy of ⊕, then their ⊕, then the merge of ⊕.
- `+` stays the sum of arrows, the CMon-enrichment, and nothing else: ⊕ is never written `+`.
  `cat.Sum` stays as it is, and its commutativity cell is declared failing until sums are
  unified.
- `discopy.scalar` gives each scalar type the strongest structure of `abc` it implements: the
  booleans under ∨ and ∧, the natural numbers and the tropical and Viterbi semirings are `Rig`s,
  the integers, floats and complex numbers are `Ring`s. A field is not a class of `abc`, so no
  scalar is one until it is.
- Polynomial and analytic functors live in `discopy.polynomial`, which imports `monoidal` and
  `group` and never `neural`. A polynomial has natural-number exponents, as in
  Joyal's species, not Spivak's exponentials. An analytic functor is a polynomial with a
  subgroup of the symmetric group on each exponent.
- What #740 puts in `neural` that is not neural moves out: the tied folds and the lax algebras
  to `para`, coalgebras to `polynomial`, and `ToStream` to `stream`.

## Consequences

The rig categories in the tree merge as follows, each in a pull request of its own:

- **Matrices.** `Matrix` on `Nat` is Mat(R), strict on objects: n ⊕ m = n + m, n ⊗ m = n·m.
  `Matrix` is its additive view as it stands, and a Kronecker view on `Nat` takes the Kronecker
  code of `Tensor.tensor`, which then calls it. `Tensor` keeps its `Dim` objects and stays a
  monoidal category of its own, not a view: a sum of `Dim`s is not a `Dim`.
- **Networks.** `Network` on `Dims` is a rig category with a premonoidal ⊗. Its additive view
  is `Network` as it stands. Its multiplicative view whiskers by batching: `Dims(n) * f` runs `f`
  on a leading axis of size `n`, as a network already does on a batch, and `f * Dims(n)` on a
  trailing one. Whiskering is functorial, but the two whiskerings commute only when one of the
  maps is linear, so `bifunctoriality` is declared failing and linear boxes are central. The
  view needs a batching box, which `Network` lacks today.
- **Python functions.** `python.additive` and `python.multiplicative` become the two views of
  one `python.Function` on sums of products. Its values are `(tag, row)`: an additive value
  `(obj, tag)` is `(tag, (obj, ))`, and a multiplicative row `xs` is `(0, xs)`. Every function
  is called as `f(*row, tag=0)`, so a multiplicative function is called as before, and an
  additive one passes its tag by keyword. The merge saves lines in four places:
  - **Plumbing.** Every structural map of either view rearranges a value without looking at it.
    It sends summand \(i\) to \(\varphi(i)\) and reads its row through \(\psi_i\), where
    \(\varphi\) and each \(\psi_i\) are `finset.Function`s. One classmethod, `reindex(phi, psi)`,
    gives the swap, the permutation and the twist of both views, the copy and the discard of ⊗,
    the merge and the noise of ⊕, and the distributors. Its inverse is the reindexing by the
    inverse bijections, so `is_swap_of` goes.
  - **`arguments`.** It is the values of each summand's row, for each tag, written once.
  - **`__call__`.** Its type checking is written once.
  - **The `len(...) == 1` special cases.** These are scattered through both classes today, and
    they move to the boundary of `__call__`.

  The products differ, so each view keeps its own `tensor` and `trace`. ⊕ dispatches on the tag
  and iterates on it, and ⊗ splits the row and takes a fixed point. The exponentials `ev`,
  `curry` and `fix` stay on ⊗. This category is distributive and not a biproduct, so it has no
  `+`.
- **Kleisli channels.** The same merge for `kleisli.additive` and `kleisli.multiplicative`. The
  `Row` and `Tagged` encodings, with their `pack` and `unpack_value`, become the one `(tag, row)`
  encoding. Every structural channel is the unit of the monad after a python `reindex`, so
  `swap`, `merge`, `copy` and `discard` are written once, in python. Each view keeps its own
  `tensor`, `trace` and condition on the monad: commutative for ⊗, Elgot for the trace of ⊕.
- **Representations.** `hopf.Representation` has `tensor` and `direct_sum` on objects. With a
  direct sum of `Intertwiner`s on arrows, Rep(H) is a rig category, and `direct_sum` becomes its
  additive view.
- **Rigs elsewhere.** The `Powerset`, `Subdistribution` and a new `Bag` monad are one
  `Monad.free_module(rig)`. `csp.Language` over `bool` and over `int` is one language over a rig.
  The sum-product of `neural.propagation` is the generalised distributive law over a rig.
  `hopf.GroupAlgebra` is the group ring R[G].
- **Polynomials elsewhere.** `lambek.cfg`'s `Operad`, `Tree` and `Algebra` are a multivariate
  polynomial, its free monad and its folds. `neural.datatype` and `neural.machine` become
  algebras and coalgebras of a polynomial, and `neural.signature`'s orbits are analytic
  monomials.

Beyond the merges:

- Nothing is removed or renamed, so every slice is an addition that can go upstream on its own.
- `Dims` keeps its `*` and its `@` and loses its five axioms to `abc`.
- A sum of arrows in a biproduct runs every term. Branching on data needs a distributive
  category such as `python`.
- Laplaza's coherence conditions are too many to state as axioms. Those that are not axioms are
  cited in the docs.
- The distributors and annihilators of `RigCategory` are `Generator`s of
  [#763](https://github.com/rel-int/discopy-next/pull/763), factories declared once with the
  rule they conclude, so `RigCategory` lands after it.

## Status

Accepted, 2026-11-30. The pull requests that carry it out are the steps of the plan's roadmap,
one per merge above.
