`abc.ClosedSymmetricCategory.exponential_swap`, the natural isomorphism from the
left exponential `y << x` to the right one `x >> y` and back, with the laws
`exponential_symmetry_left` and `exponential_symmetry_right` that it is
invertible. `currying_symmetry` composes the left curry with it, so it applies
to compact categories, whose two exponentials are not equal
([next#1017](https://github.com/rel-int/discopy-next/issues/1017)).
