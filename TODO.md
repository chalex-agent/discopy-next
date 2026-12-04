> another crazy idea we've been discussing for while with @Joseph_Fourment is to implement discopy.frobenius.Term based on the relational machine calculus https://arxiv.org/abs/2405.10801 — we could even restrict it to compact, pivotal, etc.

> make it into a second PR so we keep them small
> can we mix kappa and RMC as one term language with equations that decompose lambda into exists + push?

Stacked on #734: the restrictions of `frobenius.TermBase` as the image of a compilation of the kappa terms of the levels below, not as new classes competing with `symmetric.TermBase` and `markov.TermBase`.

- [x] Agree the plan with toumix and Joseph Fourment: one RMC language, the kappa terms a sublanguage compiled into it (a kappa to a frobenius `Kappa`, which only `desugar()` compiles further to exists and pops, as toumix ruled on 12-01; an application to pushes then the box; `let` to a redex)
- [WIP] @T-01a23e64-0733-711b-a043-717f1a72e999-2026-12-04 00:12 The compilation `markov.TermBase` to `frobenius.TermBase` as a plain functor, with its law in the property matrix: compile then evaluate equals evaluate then map. `from_kappa`, `kappa_functor` and `Call` are dropped in the merge of `main` (toumix ruled them out, and #837 broke them); a functor sends a markov term to a frobenius term only once frobenius terms are `cat.TermBase` (#931)
- [WIP] @T-01a23e64-0733-711b-a043-717f1a72e999-2026-12-04 00:12 Each level as a check on how a term uses its variables: symmetric (each popped once and pushed once, no pop of a box), markov (popped once, pushed any number of times), comarkov (its dual), compact (two occurrences each, a pop of a box allowed)
- [WIP] @T-01a23e64-0733-711b-a043-717f1a72e999-2026-12-04 00:12 The laws per level: the compiled kappa terms pass its check, a term that passes it evaluates into the category of that level
- [WIP] @T-01a23e64-0733-711b-a043-717f1a72e999-2026-12-04 00:12 Pivotal and rigid only on self-dual types (toumix, 12-02: "RMC only makes sense for pivotal categories if it's self dual"): a check that a term uses one location as a stack discipline, on types with `x.l == x.r == x`; adjoint wires stay refused
- [WIP] @T-01a23e64-0733-711b-a043-717f1a72e999-2026-12-04 00:12 Changelog fragment, and the ADR 2026-11-25 amended for the restrictions
- [WIP] @T-01a23e64-0733-711b-a043-717f1a72e999-2026-12-04 00:12 Restrict `Trace` at each level like the other sugars (after #837 and #734)
