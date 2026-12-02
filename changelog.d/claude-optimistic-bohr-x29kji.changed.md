A functor from a symmetric category asks the level of its codomain rather
than its attributes: a permutation goes to the codomain's own `permutation`
of the images of the wires when it is a `SymmetricCategory`, and swap by
swap otherwise. `symmetric.Diagram.permutation` takes a permutation of blocks
of wires and widens it into one native `Permutation` box, where it was a
composition of swaps (`Permutation.to_swaps` still gives those).
`stream.Stream` and `drawing.Drawing`, which had a swap without saying so,
are `SymmetricCategory`, and `Drawing.swap` draws one. The matrix then
checks `scalar_sliding` and `braid_naturality` on streams, up to the order
of their memory as `bifunctoriality` is ([next#514](https://github.com/rel-int/discopy-next/pull/514)).
