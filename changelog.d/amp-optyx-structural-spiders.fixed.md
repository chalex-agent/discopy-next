Comparing the rotation of a composite of `optyx.core` boxes, e.g.
`(f >> g).r` with `g.r >> f.r`, no longer recurses without end, and a
`zw.ZBox` rotates to the box with its legs swapped rather than raising
([next#PR](https://github.com/rel-int/discopy-next/pull/PR)).
