`photonic.Swap` takes the type of a mode, `Swap(1, 2, typ=qmode)`, so its delay is the swap of
delayed modes, and `photonic.Gate` takes its fields, its `dom` and `cod` as numbers of modes or
types, so its delay is built rather than raising; its dagger and conjugate, and those of
`HadamardBS`, are delayed as it is
([next#1003](https://github.com/rel-int/discopy-next/pull/1003)).
