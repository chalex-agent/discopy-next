> toumix (2026-12-03, relayed by Amp thread T-9722f7dd-89fc-4309-b982-7ecb4fbb4e36): "we need discopy.biproduct with integer matrices as plumbing, and a feedback.biproduct module too"
>
> Asked whether the plumbing should be matrices over ℕ or over ℤ: "ℕ is right"

- [WIP] @T-01a23bcd-2026-12-03 12:13 abc.BiproductCategory: Markov and comarkov, with natural copy, discard, merge and noise (Selinger 0908.3347 §6.3, Table 8 and its dual) and the bialgebra laws (Table 9); matrix.Matrix enrolled as one
- [WIP] @T-01a23bcd-2026-12-03 12:13 discopy.biproduct: an ℕ-matrix box as plumbing, copies and merges as its one-wire cases, equality by the matrix of formal sums of paths
- [ ] tests, docs page, changelog fragment, Lean ABC regenerated
- [ ] architecture table: a biproduct cell below markov/comarkov, docs built and checked in a screenshot
- [ ] feedback.biproduct (Selinger §6.4) in a second pull request
