> toumix (2026-12-03, via Puck): "we follow the same template as for para with interaction.Compact and interaction.Ribbon, interaction.Int becomes a function that dispatches to one or the other or raises if the input isn't a balanced traced category. There is an upstream issue to add the same dispatch function for Para. Then we can add their action on functors and the same function dispatches that too." The upstream issue is discopy/discopy#647 (toumix): "Take a category and return the strongest `para` construction that applies to it so that we can write `Para(Network)` instead of `para.Symmetric[Network]`"

- [x] toumix picks how `Para(C)` reads a category whose levels no single `para` class combines (asked on this PR) (toumix, 12-03: option 1)
- [x] `para.Para(C)` returns the strongest construction for C, raising on a non-symmetric C
- [x] call sites, docs and notebooks (`categorical-deep-learning` writes `Para = para.Markov[Diagram]`)
- [WIP] @T-34e6ecdf-2026-12-03 19:51 tests, changelog fragment, checks of CONTRIBUTING.md
