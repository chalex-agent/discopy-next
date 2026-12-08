`python.Ty` is `python.multiplicative.Ty`, a residuated subclass of
`monoidal.List[type]` whose `<<` and `>>` are `exp`: it is no longer the
objects of `python.additive.Function`, which are `python.additive.Ty`.
`testable.Over` and `Under` call `over` and `under` by name, so that
objects with no exponential fail a currying law loudly rather than reading
`<<` as composition.
