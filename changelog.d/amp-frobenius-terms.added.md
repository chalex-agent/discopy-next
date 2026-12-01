`discopy.frobenius.TermBase` is the relational machine calculus of Barrett,
Castle and Heijltjes (LICS 2024): a value used as a term is its push, its
`dagger` its pop, `>>` a `Sequence`, `+` a `Choice`, `.star()` a `Star`,
`A.exists(lambda x: ...)` an `Exists`, `A(lambda x: ...)` kappa abstraction
and `t.at('a')` a push on another location. A term evaluates by running the
machine on spiders into a `Hypergraph`, `Diagram.to_term` reads any frobenius
diagram back in normal form, of any number of outputs, and the dagger of a
term evaluates to the new `Diagram.converse`
([next#734](https://github.com/rel-int/discopy-next/pull/734)).
