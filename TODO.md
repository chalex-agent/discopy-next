> toumix (2026-12-03, via Puck): "we follow the same template as for para with interaction.Compact and interaction.Ribbon, interaction.Int becomes a function that dispatches to one or the other or raises if the input isn't a balanced traced category. There is an upstream issue to add the same dispatch function for Para. Then we can add their action on functors and the same function dispatches that too."

- [WIP] @T-34e6ecdf-2026-12-03 18:08 `interaction.Ribbon[C]` (C balanced traced) and `interaction.Compact[C]` (C symmetric traced, subclassing Ribbon), laid out as `para`; each declares only the structure C has
- [WIP] @T-34e6ecdf-2026-12-03 18:08 `Int(C)` dispatches to `Compact[C]` or `Ribbon[C]`, and raises a clear error on anything else
- [ ] every call site, doc and notebook moved off `interaction.Diagram`, no alias
- [ ] tests, changelog fragment, checks of CONTRIBUTING.md
