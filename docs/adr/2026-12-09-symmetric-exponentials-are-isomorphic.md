# Symmetric exponentials are isomorphic

## Context

`abc.ClosedSymmetricCategory.currying_symmetry` stated that currying on the left equals
currying on the right after a swap, which takes the two exponentials `y << x` and `x >> y` to
be one object. They are one in `closed.symmetric` and in `python.multiplicative`, and not in a
compact category, whose exponentials are `y @ x.l` and `x.r @ y`, so
[`2026-11-25-closed-is-a-package.md`](2026-11-25-closed-is-a-package.md) declared the law
inapplicable to every `abc.CompactCategory`
([#1017](https://github.com/rel-int/discopy-next/issues/1017)). A residuated monoid whose
exponentials are equal objects would not hold of compact types either. daydream6728 ruled on
2026-12-09: "would it make sense to instead require the existence of a natural isomorphism
between X >> Y and Y << X?", then "go ahead with the natural iso".

## Decision

- A symmetric closed category relates its exponentials by a morphism, not by equality of
  objects: `ClosedSymmetricCategory.exponential_swap(base, exponent)` is
  `base << exponent -> exponent >> base`, the right curry of the left evaluation after a swap,
  and `left=False` gives its inverse, the left curry of the right evaluation after a swap.
- The laws `exponential_symmetry_left` and `exponential_symmetry_right` state that the two
  are inverse, and `currying_symmetry` states that the left curry followed by
  `exponential_swap` is the right curry after a swap.
- The objects of a symmetric closed category are bounded by `abc.ResiduatedMonoid`, with no
  law of their own relating `<<` and `>>`.

## Consequences

- The three laws apply to compact categories and hold there, modulo their hypergraphs.
- In a category whose exponentials are one object, such as Python functions,
  `exponential_swap` is the identity extensionally, not syntactically.
- The free closed categories, whose curries are bubbles, declare the two new laws failing,
  as they declare `currying_symmetry`.

## Status

Accepted, 2026-12-09.
