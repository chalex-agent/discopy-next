The spiders, cups and caps of a `quantum.circuit.Circuit` are the structural
boxes of `tensor`, those of the computational basis, rather than gates, so that
the laws of spiders, duals and traces hold of circuits as circuits;
`Circuit.to_gates` makes them of `Copy`, `Match`, `Discard`, `CX`, `H`, kets and
bras for a backend ([next#987](https://github.com/rel-int/discopy-next/pull/987)).
