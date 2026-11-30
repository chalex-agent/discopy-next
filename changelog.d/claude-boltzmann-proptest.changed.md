`cat.Arrow.search` draws the shape of a derivation from the Boltzmann law of the trees of the
rules, `cat.derivations`, then types it from the boundary with `Arrow.derive`: every rule is
drawn at the same rate in every term and at every boundary, and a term has `testable.SIZE`, 1.5
leaves and 4 rules, on average. A category with a combinatorial representation draws half its
leaves from its `quotient_strategy`, at any depth, in place of `symmetric.Diagram.strategy`'s
choice between a derivation and a quotient at the root. `search(size=...)` replaces
`search(fuel=...)` and `testable.FUEL` is gone; types draw at `monoidal.TYPE_SIZE`, and
`quotient_strategy` takes `max_leaves`. `Declaration.sample` draws the arguments of a
declaration through a given `sample`, its morphism premises by `hom` when given, and `Rule.arity`
counts them, replacing `Rule.is_recursive`.
