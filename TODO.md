> define cartesian category in a new standalone PR off main so that we can merge it quickly, then rebase this branch on it

- [x] `abc.CartesianCategory(MarkovCategory)` with the naturality of copy and discard, moved from `BiproductCategory`, which subclasses it
- [x] `python.multiplicative.Function` is cartesian; regenerate `DisCoLean/ABC.lean`; changelog fragment
