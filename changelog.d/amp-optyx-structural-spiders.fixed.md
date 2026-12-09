Comparing the rotation of a composite of `optyx.core` boxes, e.g.
`(f >> g).r` with `g.r >> f.r`, no longer recurses without end, and a
`zw.ZBox` rotates to the box with its legs swapped rather than raising
([next#1011](https://github.com/rel-int/discopy-next/pull/1011)).
