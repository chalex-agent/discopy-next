> 1. discopy/drawing/planegraph.py:1059 [cubic-dev-ai[bot]] thread-root-id=4767969638
> [P1] `draw_as_wires` does not imply a binary crossing: ordinary cups and caps use it for their folded arcs. Restrict the crossing predicate in both `slide` and `strands` to braids, permutations, or arity-preserving two-wire swaps; otherwise rigid diagrams containing a cup or cap can fail during interpolation.
> 
> 2. discopy/rewrite.py:123 [cubic-dev-ai[bot]] thread-root-id=4767969653
> [P2] Rewrites cannot be serialized or deserialized correctly. Implement matching `Layer.to_tree()`/`from_tree()` serialization that preserves the context and its steps before relying on the inherited `Rewrite` serialization.
> 
> 3. discopy/drawing/backend.py:2864 [cubic-dev-ai[bot]] thread-root-id=4767969662
> [P2] This halo is always opaque white, so smooth braid or spider overlaps in colored regions leave white stripes instead of revealing the region background. Derive the halo color from the underlying region, or only apply the white halo on the neutral canvas.
> 
> 4. discopy/drawing/__init__.py:185 [cubic-dev-ai[bot]] thread-root-id=4767969678
> [P2] Reject non-positive `tween` values instead of silently treating them as one frame per step. A zero or negative frame count is not a valid animation setting and currently bypasses interpolation without warning.
> 
>     tween = params.pop("tween", 1)
>     if not isinstance(tween, int) or tween < 1:
>         raise ValueError("tween must be a positive integer")
> 
> 5. discopy/drawing/__init__.py:198 [cubic-dev-ai[bot]] thread-root-id=4767969715
> [P2] Left-to-right tweens use the drawing dimensions for the wrong axes. Swap the width and height limits when `left_to_right` is enabled, otherwise rectangular animations can be cropped or distorted.
> 
>         params.setdefault("xlim", (0, max(
>             getattr(step, "height" if params["left_to_right"] else "width")
>             for step in steps)))
>         params.setdefault("ylim", (0, max(
>             getattr(step, "width" if params["left_to_right"] else "height")
>             for step in steps)))
> 
> 6. discopy/braided.py:582 [cubic-dev-ai[bot]] thread-root-id=4767969729
> [P2] `Slide.at` accepts an empty adjacent side and creates a no-op slide when the requested braid is absent. Reject the missing wire before constructing the step so `naturality` raises `AxiomError` as intended.
> 
>         if (left and not left_wires) or (not left and not right_wires):
>             raise AxiomError(messages.NO_BRAID_TO_SLIDE.format(box, i))
>         wire = left_wires[-1:] if left else right_wires[:1]
> 
> 7. discopy/monoidal.py:2594 [cubic-dev-ai[bot]] thread-root-id=4767969743
> [P2] `interchanges_to` is not restricted to interchanges for rigid diagrams: dynamic normalization records snake removals as well. Use the monoidal normalization when constructing this interchanger-only witness, or make the method’s contract explicitly include rigid rewrites.
> 
> 8. discopy/monoidal.py:3376 [cubic-dev-ai[bot]] thread-root-id=4767969754
> [P2] `Interchange` cannot be round-tripped through the repository’s standard serialization API. Add matching `to_tree`/`from_tree` support, or make reconstruction use `top`, `bottom`, and `left` instead of the inherited `cat.Box` arguments.
> 
> 9. discopy/monoidal.py:2640 [cubic-dev-ai[bot]] thread-root-id=4767969771
> [P2] `rewrite_to` leaks `StopIteration` when diagrams have no differing layers, rather than reporting that they are not one move apart. Give the search a default and raise `AxiomError` when no differing layer exists.
> 
>             i = next((i for i, (layer, that) in enumerate(
>                 zip(self.inside, other.inside)) if layer != that), None)
>             if i is None:
>                 raise AxiomError(messages.NOT_ONE_MOVE.format(self, other))
> 
> 10. discopy/monoidal.py:2550 [cubic-dev-ai[bot]] thread-root-id=4767969785
> [P2] `normalization` rejects callable normalizers without `__name__` whenever it needs the fallback `Step`. Use a safe name fallback so `functools.partial` and callable objects remain supported.
> 
>                     getattr(normalize, "__name__", type(normalize).__name__), result.cod, diagram)

- [WIP] @T-a95462d5-2026-12-02 10:17 planegraph.py:1059 crossing predicate: draw_as_wires also covers cups and caps
- [WIP] @T-a95462d5-2026-12-02 10:17 rewrite.py:123 Layer serialisation
- [WIP] @T-a95462d5-2026-12-02 10:17 backend.py:2864 white halo in coloured regions
- [WIP] @T-a95462d5-2026-12-02 10:17 drawing/__init__.py:185 reject non-positive tween
- [WIP] @T-a95462d5-2026-12-02 10:17 drawing/__init__.py:198 left_to_right limits
- [WIP] @T-a95462d5-2026-12-02 10:17 braided.py:582 Slide.at with no wire on the side
- [WIP] @T-a95462d5-2026-12-02 10:18 monoidal.py:2594 interchanges_to on rigid diagrams records unsnakes
- [WIP] @T-a95462d5-2026-12-02 10:18 monoidal.py:3376 Interchange serialisation
- [WIP] @T-a95462d5-2026-12-02 10:18 monoidal.py:2640 rewrite_to leaks StopIteration
- [WIP] @T-a95462d5-2026-12-02 10:18 monoidal.py:2550 normalization with a normalizer without __name__
