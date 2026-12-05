> Relayed by the discopy-lean Space (Amp thread T-01a242da-2ec9-75c8-b5f5-37f3a7e61042):
>
> From toumix: "connect it to the python, implement a semicompact module and a interaction.Semicompact class then show me an example applied to streams, my intuition is it should give bidirectionality"
>
> So in rel-int/discopy-next: link the Lean compact semicategories / freeness to the Python side (ABC.FeedbackCategory, and add delay_feedback there), add a Python semicompact module and an interaction.Semicompact class mirroring the Lean structure (pair objects, posHalf/negHalf, cup at positive, cap at negative, sliding, feedback as the loop), then build a worked example on streams (discopy's stream feedback category) showing what the free compact semicategory gives there, testing toumix's intuition that it yields bidirectional streams. Say plainly if the intuition fails or only partly holds.

- [x] `abc.FeedbackCategory.delay_feedback`, the law of #980, with `ABC.lean` regenerated and its cells of the matrix
- [x] `interaction.Semicompact`: a forward and a backward leg over a symmetric feedback category, with a residual and a delayed memory
- [x] `semicompact`: these over the free symmetric feedback diagrams, and the functor a feedback functor induces
- [WIP] @T-7ee1c600-b1f1-421f-81b6-4dd90f98bb27-2026-12-05 10:31 An example on streams with its drawing: does it give bidirectionality
- [ ] Tests, docs, changelog fragment
- [ ] A Lean theorem linking `StrictFeedback` to `ABC.FeedbackCategory`, or its part of #973
