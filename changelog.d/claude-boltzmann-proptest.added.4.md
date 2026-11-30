`generator_strategy(dom=..., cod=..., name=...)` draws the generator of a given name between
given objects wherever terms are derived from generators: a box of a free category
(`Box.strategy` takes `name`), its image in `Hypergraph[C]` and `CMap[C]`, and any matrix of
`Matrix`, which has no name, so that a sampler outside discopy can make the leaves of the terms
it derives with one call per class.
