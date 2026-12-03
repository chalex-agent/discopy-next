Reidemeister I and braided snake rewrite steps for ribbon and compact diagrams:
`balanced.Untwist` (cancelling a twist and its inverse), `ribbon.Uncurl`
(yanking a curl to a twist in `ribbon` or to the identity in `compact`),
`ribbon.Uncross` (uncrossing a crossed cap or cup), and `ribbon.BraidedUnsnake`
(yanking snakes whose wire crosses itself), each with tweened `frame` methods
for `Rewrite.to_gif`, wired into `Diagram.rewrite_to` and `Diagram.normalization`
([next#855](https://github.com/rel-int/discopy-next/issues/855)).
