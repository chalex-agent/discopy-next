A box, a diagram or a whiskering of one level refuses a type of a level
that is neither above nor below its own, e.g.
`markov.Box('f', comarkov.Ty('x'), comarkov.Ty('x'))` raises a `TypeError`
where it read the type as a `markov.Ty`: `Ty.cast_ty` reads a type of a
level below only, as the tensor of two types does
([next#834](https://github.com/rel-int/discopy-next/pull/834)).
