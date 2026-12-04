Every functor class names in `requires` the abstract base class its codomain must subclass, and
`cat.Functor` raises a `TypeError` at construction when it does not, e.g. a symmetric functor
into balanced diagrams or a linear functor into tensors: send the underlying diagram with the
functor `Functor.below(cod)` instead. A linear functor requires `abc.LinearCategory`, the dual
rail `abc.BraidedCategory`, a pregroup functor `abc.RigidCategory` and `quantum.channel.Functor`
`abc.CompactCategory`. A symmetric functor no longer sends a swap to a braid, a monoidal functor
no longer folds a layer into a category that is not monoidal, e.g. a Kleisli
`multiplicative.Channel`, and `lambek.cfg.Operad` is a category class rather than an instance
([next#932](https://github.com/rel-int/discopy-next/pull/932)).
