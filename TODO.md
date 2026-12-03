> mmmh this makes me think we should split Term and Diagram altogether so there's no confusion possible: any good reason why we should keep Term a subclass of Box? at first it was mostly so that we could keep a single Functor class acting on both, but that's also possible with separate hierarchies

> the main use case would be the other way around: a functor that sends a constant to a diagram
>
> but yes this is way cleaner without the weird confusion that Term is a subclass of Box
>
> for Kappa vs Abstraction maybe they are useful to keep separate if we give them two separate translations to diagram? Kappa over X goes to a diagram with dom X and cod Y while Abstraction gives empty dom and cod X >> Y? In that case we'd better rename Abstraction to Lambda

Terms and diagrams as separate hierarchies at every level: no term is a `Box`, `eval` (a functor sending each constant to a diagram) is the only bridge.

- [x] `closed.monoidal.TermBase` and `closed.markov.TermBase` stop subclassing `Box`; a term keeps its context type and its `cod`, `>>` and `<<` on terms are no longer diagram composition
- [x] `Functor` on terms: a functor whose `ar_map` sends a constant to a diagram evaluates a term, at every level, `cat` up; a term-to-term branch only where the codomain declares a term factory
- [x] Rename `Abstraction` to `Lambda`, with a deprecated alias: a `Lambda` over `X` evaluates to a diagram of empty domain and codomain `X >> Y`, a `Kappa` over `X` to one of domain `X` and codomain `Y`
- [x] Decide the spelling of each at the closed levels: `A(lambda x: e)` is a `Lambda` there, so the `Kappa` a level below prints needs its own, e.g. `A.kappa(lambda x: e)`
- [x] Update `lambek` (categorial, abstract, proof nets), `kleisli.token` and the notebooks that use `Abstraction` or a term as a box
- [WIP] @T-e616f057-2026-12-03 16:06 Laws in the property matrix: `eval` is a functor on closed terms; the `Lambda` and the `Kappa` of a term are equal up to currying
- [WIP] @T-e616f057-2026-12-03 16:12 Changelog fragment and an ADR: terms are not boxes
- [x] Below `closed`, refuse a kappa of no variables over a body with a stack, e.g. `Ty()(lambda: x(lambda a: h(a)))`: from `closed` up the same term is the `Lambda` of its body (toumix, 12-01); `test/monoidal.py::test_kappa_errors` asserts it is accepted today
- [x] One reading per abstraction (toumix, 12-01): `A(lambda x: e)` is a kappa only as the outermost abstraction of a term or the head of a redex (`let`), a lambda anywhere else from `closed` up, refused anywhere else below it; this drops the kappas that join the stack at its back (`Kappa.front`, `head is None`) and the nested-kappa test of #734
- [x] `Let` its own node, introduced at `monoidal`: `cat` only has the kappa of a single variable, outermost, around applications, e.g. `X(lambda x: f(g(h(x))))` (toumix, 12-01); `let` and beta reduction move from `cat` to `monoidal`
- [x] `Trace` term from `traced` and `feedback` up: `U.trace(lambda w: e)` binds `w : U` (`U.delay()` at the feedback levels) and feeds the last `U` outputs of `e` back, so `x(lambda a: u.trace(lambda w: f(a, w)))` evaluates to `f.trace()`; hand-written terms at those levels instead of `kappa_calculus` (toumix, 12-01)
- [WIP] @T-a455b24e-2026-12-03 15:49 Variable names on wires (toumix, 12-01): a wire that needs a binding (an input of the kappa, an output of a `let` that cannot be inlined) carries its variable's name as data on the wire, not a `Colour`, drawn `x: X`, or `x: X at a` on a location `a` other than the default; a wire inside a tree carries none
- [x] `canonical_form` (toumix, 12-01): inline a `let` whose expression has one output used once, move a `let` nested on the left to the right, never reduce a lambda; `to_term` inlines every tree and nests lets on the right; the `reading` law becomes `t.eval().to_term() == t.canonical_form()`, up to interchange in `monoidal`
- [WIP] @T-a455b24e-2026-12-03 14:09 A term language for feedback categories, stacked like #853 (toumix, 12-02, in Puck T-01a23c31: "We need a term language for feedback categories", then "all your recommendations make sense, only nitpick is we should have the state as last argument of the binder not the first"): `S.feedback(lambda *xs, s: (*ys, s_next))` with `s : S.delay()` evaluating to `Feedback`, `S.trace` keeping `w : S`, `wait(e)` and `f.d` as terms, the feedback axioms as rewrites (sliding along isomorphisms only), `to_term` reading feedback back, and terms checked against streams (#843)
