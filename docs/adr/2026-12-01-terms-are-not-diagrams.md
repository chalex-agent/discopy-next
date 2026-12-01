# Terms are not diagrams

## Context

Every level of the hierarchy has terms: the kappa terms below `closed`
([#658](https://github.com/rel-int/discopy-next/pull/658)), the lambda terms of `closed.monoidal`
and `closed.markov`, and the relational machine terms of `frobenius`
([#734](https://github.com/rel-int/discopy-next/pull/734)). The lambda terms subclass `Box`, so a
term is also a diagram and `t >> u` composes it as one. The relational machine calculus has a
sequence of its own, which agrees with the composition of diagrams only when the stacks match at
every location and the terms share no free variable: two readings of one operator. Alexis ruled,
on 2026-12-01:

> any good reason why we should keep Term a subclass of Box? at first it was mostly so that we
> could keep a single Functor class acting on both, but that's also possible with separate
> hierarchies

> the main use case would be the other way around: a functor that sends a constant to a diagram

> for Kappa vs Abstraction maybe they are useful to keep separate if we give them two separate
> translations to diagram? Kappa over X goes to a diagram with dom X and cod Y while Abstraction
> gives empty dom and cod X >> Y? In that case we'd better rename Abstraction to Lambda

> yes I think it would be best to have only one reading for this, kappa only as the outermost
> abstraction otherwise we have to deal with the lambda/kappa ambiguity right?

> of course let should be its own node, and it should be introduced for monoidal not cat, cat
> only has kappa of a single variable in the most boring way X(lambda x: f(g(h(x)))

> a separate binding for trace makes a lot of sense, let's implement that! then we can desugar it
> to pop then push

> yes let's add the variable names and also draw them as wire labels eg 'x: X' for a variable x
> of type X

> also location should show on the wire label eg x: X @ loc

and earlier the same day, for the terms of `frobenius`: "let's keep as much sugar as possible and
only desugar explicitly". The ruling of 2026-11-20 stands: there is no `kappa` method, a type
applied to a Python function is the abstraction.

## Decision

- Terms and diagrams are two hierarchies: no term is a `Box`, `>>` and `<<` on terms are never
  the composition of diagrams, and `t >> u` is `u << t` at every level. A term evaluates to a
  diagram by a functor that sends each constant to a diagram; a functor sends a term to a term
  only when its codomain declares a term factory.
- `A(lambda x: e)` is a `Kappa` when it is the outermost abstraction of a term, of domain `A`.
  Anywhere else it is a `Lambda` from `closed` up, of empty domain and codomain `A >> B`, and it
  is refused below `closed`, which has no exponential. `Abstraction` is renamed `Lambda`.
- `cat` has the kappa of one variable around a sequence of applications and nothing else, so
  that its terms are in normal form. `Let` is a node of its own from `monoidal` up, and beta
  reduction is the inlining of a `let`. Below `closed`, a kappa of no variable over a body with a
  stack is refused.
- `U.trace(lambda w: e)` is a `Trace` from `traced` and `feedback` up: it binds `w : U` in `e`,
  `w : U.delay()` at the feedback levels, and feeds the last `U` outputs of `e` back into it, the
  letrec of Hasegawa, "Recursion from cyclic sharing" (1997), so that
  `x(lambda a: u.trace(lambda w: f(a, w)))` evaluates to `f.trace()`. Those levels get hand-written terms instead of generated ones; in `frobenius` a
  `Trace` is sugar, which `desugar()` compiles to a pop of the outputs fed back into `w`, then a
  push.
- Each wire of the diagram of a term carries the name of its variable, as data on the wire and
  not a `Colour`, which sits between wires: `eval` keeps the names, `to_term` reads them back,
  so that `t.eval().to_term() == t` on the nose, and a drawing labels such a wire `x: X`. Alpha
  equivalence is renaming wires. The location of a relational machine term,
  [#839](https://github.com/rel-int/discopy-next/issues/839), is data on the wire of the same kind,
  drawn after the type: `x: X @ loc`, and `x: X` on the default location.
- `Application(func, args)` is the one node for applying a term, a box applied to values
  included, and a sugar such as `Kappa` or `Let` stays a node until `desugar()` compiles it.
- The law that relates the two compositions is a law of evaluation: `(t >> u).eval()` is
  `t.eval() >> u.eval()` when the codomain of `t` is the domain of `u` and they share no free
  variable.

## Consequences

- The lambda terms of `closed` lose the methods of `Box`: a term drawn or composed as a diagram
  is evaluated first, and `Functor` gains a branch on terms at every level, `cat` up.
- A kappa printed below `closed` reads as the same term above it, but an inner abstraction does
  not: from `closed` up it is a lambda, which evaluates to the same diagram up to currying. This
  narrows the ruling of 2026-11-25 that `A(lambda x: e)` means a lambda abstraction to the
  abstractions that are not outermost.
- The kappas that bind variables behind the stack (`Kappa.front`, a `head` of `None`) and the
  redexes of `cat` (`let`, `Application.contractible`) go, with the tests of them; `lambek`,
  `kleisli` and the notebooks that use `Abstraction` or a term as a box are updated, and
  `Abstraction` stays a deprecated alias.
- No method compiles a term of one level into another, e.g. no `to_frobenius`: a functor does.

## Status

Accepted on 2026-12-01, carried out by
[#837](https://github.com/rel-int/discopy-next/pull/837), then
[#734](https://github.com/rel-int/discopy-next/pull/734) and
[#833](https://github.com/rel-int/discopy-next/pull/833).
