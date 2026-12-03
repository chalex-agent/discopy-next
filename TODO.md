> toumix (2026-12-03, via Puck): "we follow the same template as for para with interaction.Compact and interaction.Ribbon, interaction.Int becomes a function that dispatches to one or the other or raises if the input isn't a balanced traced category. There is an upstream issue to add the same dispatch function for Para. Then we can add their action on functors and the same function dispatches that too."

- [WIP] @T-34e6ecdf-2026-12-03 20:09 `interaction.Functor`: `Int(F)` for a functor F between balanced traced categories maps both halves of a type and the inside of a diagram by F
- [WIP] @T-34e6ecdf-2026-12-03 20:09 `para.Functor`: `Para(F)` for a functor F between symmetric categories maps the four types and the inside by F
- [ ] laws: `Int(F >> G) == Int(F) >> Int(G)`, `Int(id) == id`, functoriality on diagrams, and the same for `Para`
- [ ] docs, changelog fragment, checks of CONTRIBUTING.md
