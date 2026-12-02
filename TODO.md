> for rewrites: let's generalise interchangers to layers with more than one box

> Go with your suggestion: one Interchange class, a merge step, option (a) first

- [x] (a) `Rewrite.foliation`: each step as early as it can, at once with the steps it does not touch, by `Layer.commute` and `Layer.merge`
- [x] Merge step: `f @ x >> x @ g` to the one layer `f @ g`, its dagger the split, so that `foliation` and `to_staircases` are rewrites too, filed as #863
- [x] `Interchange` of layers with several boxes, and `Interchange.at` on them, filed as #863
- [x] Drawing: `Drawing.interpolate` matching the boxes of two drawings up to a permutation, not only one transposition, so that a merge and a layer interchange animate, filed as #863
- [x] Docs, tests, changelog entry and the checks of CONTRIBUTING.md
