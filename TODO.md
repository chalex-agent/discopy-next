> cubic-dev-ai review 6174641155 on 7f53c023, 8 issues found across 59 files:
> 1. [P1] discopy/cat.py:2943 The generated `Let` is never marked as a statement, so `Application.outermost` rejects its `Kappa` function and multi-output diagrams cannot be converted to terms.
> 2. [P1] discopy/closed/monoidal.py:686 This vacuous `all(...)` makes variable-only terms map as internal-language terms into codomains such as `CMap`, which do not support terms.
> 3. [P2] discopy/cat.py:1390 Composing a functor with a term-valued `ar_map` now calls `Functor.__call__` on the term, which rejects terms as non-`Arrow`.
> 4. [P2] docs/adr/2026-12-01-terms-are-not-diagrams.md:69 This overstates the domain of inner lambdas: a nested `Lambda` retains any surrounding free variables, so its domain is not generally empty.
> 5. [P2] docs/adr/2026-12-01-terms-are-not-diagrams.md:101 The reading equation must close the term before comparing it with the diagram readback. Use `t.closure().canonical_form()` as in `TermBase.reading`.
> 6. [P2] changelog.d/amp-trace-term.added.md:1 This changelog entry omits the newly supported `feedback.spacial` and `feedback.biproduct` levels.
> 7. [P3] discopy/biproduct.py:915 The new public `biproduct.Let` class is omitted from this module's API summary.
> 8. [P3] changelog.d/amp-terms-not-boxes.removed.md:1 Reword as "ordinary application refuses a kappa as its function or argument".

- [ ] 1: reply, no change: the generated Let inherits statement = True, and multi-output diagrams read back as let terms at every level
- [WIP] @T-e616f057-2026-12-03 17:13 2: map a term to a term only into a closed Diagram category, evaluate it otherwise (CMap), with a regression test
- [ ] 3: reply, no change: below closed a functor does not take a term as the image of a box, F(f) already raises; the closed composite works
- [ ] 4, 5: fix the domain of an inner lambda and the closure in the reading equation in the ADR
- [ ] 6, 8: list every feedback level of TraceTerm and reword the kappa restriction in the changelog
- [ ] 7: add Let to the summary of biproduct
