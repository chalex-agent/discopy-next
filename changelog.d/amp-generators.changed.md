The `*_factory` class attributes are gone: each generator is a slot declared
once, with `@Diagram.slot` above its class, e.g. `symmetric.Diagram.Swap`, and
every level below builds its own subclass of it on first access, e.g.
`markov.Swap`, so that a module writes only the classes it changes, with
`@Diagram.extend`. A generator concluding a rule, e.g. `Braid` of
`BraidedCategory.braiding`, knows its `rule` and its `premises`, which a
functor reads instead of matching the class of each box. A box rebuilds and
serialises from its `serialised_attrs`, with no `to_tree` or `from_tree` of its
own, and `feedback.structural_boxes` is gone with the `Wait`, `Feedback`,
`Feedforward` and `Trace` slots. Reading or assigning an old `*_factory` still
works, with a `DeprecationWarning`
([next#763](https://github.com/rel-int/discopy-next/pull/763)).
