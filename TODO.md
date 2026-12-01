> yes fold them
> do we really need it in the abc? sounds more like an implementation detail

- [WIP] @T-0729b388-2026-12-01 16:50 Ty.cast is the one cast: it reads a type of a level below as one of its level, as cast_ty did, and builds a type from wires
- [WIP] @T-0729b388-2026-12-01 16:50 Remove cast_ty from monoidal.Ty and from the monoids of discopy.abc; Layer, Diagram, Hypergraph and CMap call cast
- [WIP] @T-0729b388-2026-12-01 16:50 Update the tests, the decision record and the unreleased changelog fragments that name cast_ty
