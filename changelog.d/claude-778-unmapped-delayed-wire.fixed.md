A feedback functor into a codomain whose objects have no delay, e.g.
`Matrix` or `python.Function`, sends a delayed wire that its mapping
`ob_map` does not map to the image of the wire, as it does a delayed box,
instead of raising `KeyError`
([next#786](https://github.com/rel-int/discopy-next/pull/786)).
