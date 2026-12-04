A term of the relational machine calculus says whether it lives in a level
below `frobenius`, by how it uses its variables: `frobenius.TermBase.lives_in`
takes `symmetric.Diagram` (each variable popped once then pushed once, no box
popped), `markov.Diagram` (popped once, pushed any number of times),
`comarkov.Diagram` (its dual) or `compact.Diagram` (each variable used twice,
boxes popped too), and the law `restriction_soundness` checks that such a term
evaluates to a hypergraph of that level
([next#833](https://github.com/rel-int/discopy-next/pull/833)).
