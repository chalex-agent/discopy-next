`discopy.frobenius.TermBase.from_kappa` compiles a kappa term of `markov`, or of a level
below it, to a term of the relational machine calculus, keeping its sugar: a kappa is a
`Kappa`, an application a `Call` and a `let` a `let`, each compiled further only by
`desugar()`, and a box applied to its first arguments pops the rest
([next#833](https://github.com/rel-int/discopy-next/pull/833)).
