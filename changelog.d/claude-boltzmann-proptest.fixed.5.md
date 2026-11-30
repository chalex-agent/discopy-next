`frobenius.Diagram.str_transparency` is declared failing: a feedback is a box of its hypergraph
whose argument compares as a diagram, so a wiring inside it whose string reads its layers back
in another order makes another hypergraph. `feedback.closed.symmetric.Diagram.map_agreement`
is declared failing: the map of a delayed evaluation does not type and that of the curry of a
left trace is another hypergraph. `proptest/corpus/` holds a witness of each.
