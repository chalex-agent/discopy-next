`testable.PROVIDERS` holds `Provider`s, partial maps from a declaration to a strategy of its
sequents, which `Declaration.sequents` tries in order before drawing them itself, so that a
plugin, e.g. a Boltzmann sampler, supplies the arguments of the laws it covers without patching
`Axiom.sequents`. `Declaration.provider` names the one that draws, and each cell of the
property matrix notes it.
