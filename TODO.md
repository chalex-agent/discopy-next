> Fix #967 and the failing `proptest` job on `main` (`peirce.beta.Diagram.rotate_contravariance_rigid` hitting `RecursionError`) in `rel-int/discopy-next`, open a PR, get CI and cubic green, and merge into `main`.

- [x] Define feedback.closed.symmetric.Functor.__call__ as a method so its super() reaches rigid.Functor, and audit the other class-body aliases in discopy/
- [WIP] @T-6a520610-2026-12-04 16:36 Regression tests: a rotated frobenius bubble to_hypergraph, a rotated peirce.beta.Cut up_to and rotate_contravariance_rigid
- [ ] Changelog fragment, proptest cells and next-checks
