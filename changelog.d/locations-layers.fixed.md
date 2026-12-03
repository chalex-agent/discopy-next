Enforce pairwise disjoint box `locations` in `Layer`, `Layer.tensor`,
`Layer.merge`, `foliation`, and `Hypergraph.to_diagram`; propagate inner
`locations` through compound boxes (`Bubble`, `Trace`, `Feedback`, `Curry`,
`Bang`, `Sum`, `Controlled`); make `Diagram.place` confluent on equal offsets;
and respect `locations` in `CMap.match` and kappa term reduction (`to_term`,
`Application.canonical_form`, `Let.canonical_form`, `Let.normal_form`).
