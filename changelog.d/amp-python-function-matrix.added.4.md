`abc.CommutativeResiduatedMonoid`, a residuated monoid whose two
exponentials coincide, `x << y == y >> x`, stated by its law
`exponential_symmetry`: the objects of a symmetric closed category, e.g.
`closed.symmetric.Ty` and `python.multiplicative.Ty`. `closed.monoidal.Ty` is an
`abc.ResiduatedMonoid`. The law is declared failing on the `Nat` of a
closed type ([next#1016](https://github.com/rel-int/discopy-next/issues/1016))
and on compact types
([next#1017](https://github.com/rel-int/discopy-next/issues/1017)).
