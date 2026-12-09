DisCoLean's architecture scaffold shares unindexed arrows across diagram
levels, with typing proofs bundled in homs and `C0`/`C1` parameters in the
generated ABC interfaces. The staircase model of the coherence theorem is
the encoding of a diagram on wires, a domain and the boxes at their offsets,
and shares the signature of monoidal diagrams; decoding and encoding are
proved inverse up to splitting into staircases, and the coherence theorem is
proved of monoidal diagrams up to interchange: evaluation is the unique
functor to a lawful model, up to its relation
([next#670](https://github.com/rel-int/discopy-next/issues/670)).
The layer signatures are informed by DisCoPy's factory declarations, without
replicating their mechanism. A typed path evaluator is shared between `cat`
and monoidal diagrams, with separate interpretations for boxes and plumbing
and support for semantic codomains.
Monoidal and symmetric layers share a checked normalised-word constructor;
symmetric plumbing supplies finite permutations and atomic swaps, with
identity permutations represented by empty diagrams rather than layers.
The diagram hierarchy now has spacial, braided and balanced scaffolds:
braid plumbing stores Garside coordinates, balanced boxes add signed atomic
twists, and the maps to symmetric diagrams have bundled typing signatures.
General braid normalisation, level maps and their proofs remain stubs.
Generated model classes now bundle the chosen setoid and inherited laws;
typed functors preserve those relations rather than literal arrow equality.
The shared architecture extends through symmetric, with typed normalisation
and optional term presentations. Coloured wires form a category of region
paths, enriched layers reuse the same component words, and an unindexed
2-category interface specifies horizontal composition and interchange.
New law proofs and several algorithms remain explicit `sorry` stubs.
Monoidal diagrams now compare up to interchange in Lean: `encode`/`decode`,
`to_staircases`, `interchange`, `InterchangeEquation.orbit` and `normalize`
compute as in Python, the orbit decides the chosen relation and
`normal_form` takes a proof that no step repeats. A step is proved to keep
the boundary, land on a staircase and, for discrete plumbing, be undone by
another, so that for discrete plumbing the orbit, whose fuel is proved to
suffice, decides the relation. `normalize` is proved to end where no right
interchanger applies, and the normal form is complete on boundary-connected
diagrams: right interchangers are proved locally confluent, and their
termination there is cited from Delpeuch and Vicary, unproved.
Whiskering and the tensor of monoidal diagrams compute as in Python's
`Layer.normalise`, merging wires into adjacent plumbing, with their
boundaries proved; the laws of free arrows are proved, and those of monoidal
diagrams wherever they hold on the nose, the associativity of the tensor
included for strict plumbing, and bifunctoriality up to interchange for
discrete plumbing, and that interchange is a congruence for composition and
tensor. Splitting a diagram into staircases is proved to always decode, so
every monoidal law is proved with no `sorry` for discrete plumbing.
The oracle and its differential test now cover `Monoidal.Diagram`, with
several boxes per layer: composition, tensor, whiskering, `to_staircases`,
`interchange`, `normalize`, `normal_form` and equality up to interchange
agree with `discopy.monoidal`; Lean's `interchange` now fails, as Python's
does, on a layer with several boxes when `i = j`.
DisCoLean now uses DisCoPy's names, e.g. `to_staircases`, `normal_form` and
`boxes_and_offsets`, and indents the namespaces of classes and data
structures.
