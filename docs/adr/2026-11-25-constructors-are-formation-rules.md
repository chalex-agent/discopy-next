# Constructors are formation rules of the objects

## Context

The morphisms of a free category are derived from its rules, e.g. `cut` and `mix`: a rule is a
sequent with morphisms as premises and a morphism as conclusion. The objects were not derived
from anything. `Tensor`, `L`, `R`, `Delay`, `Bang`, `Over`, `Under`, `Unit` and `Repeat` built
object expressions in the signatures of rules and axioms, and nothing declared which of them a
class of objects has. A sampler, or any reader of the declarations, could derive morphisms but
had to know the objects by other means.

## Decision

The objects of a category are the morphisms of a category of their own, a `ColouredMonoid`
between colours, and a constructor is a rule of it. `Constructor` subclasses `Rule`, and the
constructor `K` decorates its rule, `@K`, on the class of objects whose structure it is: the
`cut` of a coloured monoid is the `Tensor` and its `ax` the `Unit`, with `form_repeat`; a
`ResiduatedMonoid` has `form_over` and `form_under`, a `Pregroup` `form_l` and `form_r`, a
`DelayMonoid` `form_delay` and a `BangMonoid` `form_bang`. `Testable.constructors` lists the
rules of a class that are constructors.

## Consequences

- Objects are derived by the same machinery as morphisms, and the property matrix checks every
  formation rule of every class of objects it enrols.
- A class whose objects lack a former declares it inapplicable, as `interaction.Ty` does for
  pair types.
- `feedback.Ty` is a `DelayMonoid`, `linear.monoidal.Ty` a `BangMonoid` and
  `closed.monoidal.Ty` a `ResiduatedMonoid`.
- `discopy.lean` leaves formation rules out: each is an operation its structures already have.
- The equations between objects, e.g. `x.r.l == x`, are axioms of their own.

## Status

Accepted, 2026-11-25.
