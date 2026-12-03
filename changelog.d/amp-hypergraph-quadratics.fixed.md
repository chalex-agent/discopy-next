`hypergraph.Rewriter` keeps its boxes ranked in a topological order as it
rewrites, so that `is_convex` stops at the last box writing into a match
rather than walking the whole cone below it, and `Rewriter.normalize` is
linear rather than quadratic on a chain
([next#PR](https://github.com/rel-int/discopy-next/pull/PR)).
