`monoidal.Ty.cast` refuses a type of a level below over other wires:
`Nat.cast(Ty('x'))` raises a `TypeError`, where it read the length of the
type and gave `Nat(1)`. A `Hypergraph` and a `CMap` read a string at their
boundary as a type, as a box does
([next#835](https://github.com/rel-int/discopy-next/pull/835)).
