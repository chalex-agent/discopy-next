> enroll python.additive.Function in the property testing too

- [x] `Divergence` and `fixed_point` move to `python.function`, shared by both sides; the additive trace raises `Divergence` on a cycle instead of looping
- [x] `python.additive.Function` has a table `strategy` and compares by a graph where `Divergence` is ⊥
- [x] the matrix cells of `python.additive` settle, each failure declared with an issue, plus changelog fragment and next-checks
