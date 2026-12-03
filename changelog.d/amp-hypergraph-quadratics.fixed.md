`hypergraph.Rewriter` keeps its boxes ranked in a topological order as it
rewrites, so that `is_convex` stops at the last box writing into a match
rather than walking the whole cone below it, and `Rewriter.normalize` is
linear rather than quadratic on a chain; a composition, a tensor or a cut of
`Hypergraph` checks the types of the spiders it fuses or adds, passed as
its new `unchecked` keyword, rather than of every spider again
([next#PR](https://github.com/rel-int/discopy-next/pull/PR)).
