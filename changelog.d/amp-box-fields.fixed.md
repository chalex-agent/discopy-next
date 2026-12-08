The optyx boxes of the #773 family follow the ADR "A box's constructor takes its fields": a `zx`
spider and a `zw.ZBox` take their type, so their delay is the box on the delayed type rather than
the undelayed box; `Measure`, `Encode`, `Channel`, `CQMap` and `Feedback` delay with their Kraus
map, density matrix or body; the dagger of a channel or a `CQMap` keeps its class, e.g.
`classical.Not().dagger().dagger() == classical.Not()`, and `photonic.BBS` takes `is_dagger`, so
`BS.dagger().dagger() == BS`; and `zw.Select`, a `zw.ZBox` and the dagger of a `Not` load their own
tree ([next#990](https://github.com/rel-int/discopy-next/pull/986)).
