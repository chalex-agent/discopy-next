> another crazy idea we've been discussing for while with @Joseph_Fourment is to implement discopy.frobenius.Term based on the relational machine calculus https://arxiv.org/abs/2405.10801 — we could even restrict it to compact, pivotal, etc.

> discussing with @user_01M60ZNDDTYM6A278J514WBXK5, i think we want to preserve the fact that `A(lambda x: e)` means lambda-abstraction, while other sorts of binders would require an extra method on `Ty`, like `A.exists(lambda x: e)`. this way terms from one level would also work on higher levels of the hierarchy, but now as syntactic sugar. i also think we want locations from the beginning, so that we can more easily implement compilation to frobenius terms.

- [x] Read the paper and agree the design and the syntax with toumix and Joseph Fourment
- [x] `frobenius.TermBase`: values, push, pop, sequence, choice, star, exists, locations
- [x] Evaluation by the machine on spiders, `from_diagram`, `normal_form`, `Diagram.converse`
- [x] Laws in the property matrix: eta, normal forms, reading, dagger, functoriality
- [x] Changelog fragment, ADR 2026-11-25, the paper's examples as a test
- [x] State β and ν as laws, which needs substitution on terms
- [x] Draw choices into the strategy, and compare formal sums up to their hypergraphs
- [x] The restrictions, one pull request each: compact, symmetric, markov, comarkov; pivotal and rigid as a hypothesis, filed as #833
- [x] Review of the syntax and the design by toumix and Joseph Fourment: toumix, 12-02, "it looks awesome actually", "keep on building then!", discussing it with Chris Barrett
- [x] The head of the stack is the first wire and a sequence is written `N << M`, `>>` the other spelling (toumix 12-01, PR comment 7312788241): nested kappas agree with markov
- [x] Review 11-30 (PR comment 7277680761), 1: failure has every type, `M + TermBase.zero()`
- [x] Review 2: `to_term()` and a kappa on the subclasses of `frobenius.Diagram` (tensor, zx, pregroup), `Ty.term_factory`
- [x] Review 4: `let` and a kappa applied to values, so the terms markov prints read here
- [x] Review 5 and 6: `normal_form` keeps the locations, a chain of sequences composes its typing once
- [x] Review, docs and small: the ADR quotes the rulings, beta is linear in the variable, a normal form is a section; no two variables of one name, no variable shadowing a type
- [x] Review 11-30, left open: `Sum.to_term()` reads a sum as a choice, `converse()` of a pregroup diagram holds as an involution (checked), one union-find for `Machine` and `hypergraph` filed as #875
- [x] A wire joined to its adjoint (a pregroup cup, a word typed `n.r`) stays refused: no term language reads pregroup diagrams, which can have cycles; their terms are ACG abstract terms, almost linear (copying ground types is fine), sent down by a lexicon (toumix, 12-02)
- [WIP] @T-aa6d903b-2026-12-03 16:04 A spider with a phase (zx): the phase on the binder that makes the spider, `x.exists(lambda a: ..., phase=p)` (toumix, 12-02)
- [ ] After #837: the terms as `cat.TermBase` with alpha-equivalence and its `Application(func, arg)`, no `Kappa` or `Call` of their own (ADR 2026-12-01)
- [x] Explicit kappa abstraction: `A(lambda x: e)` is a `Kappa` printed as such, compiled to exists and pops only by `desugar()` (toumix, 12-01)
- [ ] `Trace` in frobenius (after #837): `U.trace(lambda w: e)` as sugar, `desugar()` compiles it to a pop of the fed-back outputs into `w`, then a push
