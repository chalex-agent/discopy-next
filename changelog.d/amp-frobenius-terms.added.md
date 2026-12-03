`discopy.frobenius.TermBase` is the relational machine calculus of Barrett,
Castle and Heijltjes (LICS 2024): a value used as a term is its push, its
`dagger` its pop, `N << M` a `Sequence` that runs `M` then `N`, `+` a `Choice`,
`.star()` a `Star`, `A.exists(lambda x: ..., phase=p)` an `Exists` whose
spider has phase `p`, so that zx diagrams read back too, `A(lambda x: ...)`
a `Kappa`, compiled to an `Exists` and pops only by `desugar()`, `let` its redex and `t.at('a')` a push on another location.
The head of a stack is its first wire, so that a term reads from left to right
as its outputs do and the terms a level below prints read at this one. A term
evaluates by running the machine on spiders into a `Hypergraph`, in the
category of its boxes, `Diagram.to_term` reads any frobenius diagram back in
normal form, of any number of outputs, and the dagger of a term evaluates to
the new `Diagram.converse`. Its laws include beta, scope extrusion and the
exchange of binders, with `∃x. M = M` declared failing since an unused binder is
a spider with no leg; a frobenius `Equation` compares a formal `Sum` as the
multiset of the hypergraphs of its terms, and a sum reads back as a choice
([next#734](https://github.com/rel-int/discopy-next/pull/734)).
