`utils.Node` prints the `repr` of its data rather than their `str`, so a
node, and a drawing holding it, reads back from its `repr`
with no variable named, e.g. two types of one name and different colours
([next#916](https://github.com/rel-int/discopy-next/pull/916)).
