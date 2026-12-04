DisCoLean's architecture scaffold shares unindexed arrows across diagram
levels, with typing proofs bundled in homs and `C0`/`C1` parameters in the
generated ABC interfaces. The legacy staircase model remains separate;
the new normalisation and typed coherence proofs are work in progress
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
