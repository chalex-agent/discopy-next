> cubic-dev-ai, review of 82ad088:
> 1. braided.py:472 [P2] `Slide.__repr__` drops the optional `braid` argument, so custom-braid slides do not round-trip through their representation.
> 2. docs/adr/2026-11-25-rewrites-are-explicit-2-cells.md:42 [P2] The consequence overstates the decision: `Rewrite.frames` still infers laxator motion with `Drawing.interpolate`.
> 3. rewrite.py:378 [P2] `Rewrite.to_gif` drops the diagram category's `draw_left_to_right` default.
> 4. monoidal.py:2657 [P2] `rewrite_to` can return a rewrite whose domain is not `self` when either diagram has multiple boxes in a layer.
> 5. backend.py:1181 [P2] Left-to-right smooth GIFs lose braid and spider halos because `Transposed` inherits the no-op `Backend.draw_halo`.

- [WIP] @T-a95462d5-2026-12-02 10:46 braided.py:472 Slide repr drops braid
- [WIP] @T-a95462d5-2026-12-02 10:46 ADR: laxators are inferred, not data
- [WIP] @T-a95462d5-2026-12-02 10:46 rewrite.py:378 to_gif default left_to_right
- [WIP] @T-a95462d5-2026-12-02 10:47 monoidal.py:2657 rewrite_to with several boxes in a layer
- [WIP] @T-a95462d5-2026-12-02 10:47 backend.py:1181 Transposed.draw_halo
