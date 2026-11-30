The `*_factory` class attributes are gone: each generator is a factory declared
once, with `@Diagram.factory` above its class, e.g. `symmetric.Diagram.Swap`, and
every level below builds its own subclass of it on first access, e.g.
`markov.Swap`, so that a module writes only the classes it changes, with
`@Diagram.extend`. A generator concluding a rule, e.g. `Braid` of
`BraidedCategory.braiding`, knows its `rule` and its `premises`, which a
functor reads instead of matching the class of each box. A box rebuilds,
serialises and prints its `repr` from its fields, and a box built from the
arguments of its constructor, e.g. a swap or a cup, subclasses
`cat.Structural`, which gives them to a pickle and a delay. An optyx box keeps
the arguments of its constructor, which its `serialised_attrs` name, so that it
rebuilds, prints and serialises as any other, and its tree changes accordingly.
`feedback.structural_boxes` is gone with the `Wait`, `Feedback`, `Feedforward`
and `Trace` factories. The class attribute `factory` that the `@factory`
decorator sets is now spelled `ar`, as it already was too, freeing the name for
`@Diagram.factory`. The objects `ob` of a diagram category and the `Atom`
of a type are factories too, so that a level whose type adds nothing writes
none, and a class assigned in a level's body to the name of a factory it
inherits extends it rather than hiding it from the levels below. Reading or
assigning an old `*_factory` still works, with a `DeprecationWarning`
([next#763](https://github.com/rel-int/discopy-next/pull/763)).
