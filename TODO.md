> cubic-dev-ai review 6174864703 on 6282ed5d, 7 new issues:
> 9. [P2] discopy/closed/monoidal.py:692 Callable `ar_map` values that are terms are not evaluated when the functor is applied directly to a `Box`.
> 10. [P2] docs/adr/2026-12-01-terms-are-not-diagrams.md:130 This consequence contradicts the existing API: `closed.monoidal.TermBase.to_closed()` is a cross-level term conversion.
> 11. [P2] discopy/feedback/__init__.py:1436 `binder` cannot be constructed when the traced body has any free input variables.
> 12. [P2] discopy/closed/monoidal.py:826 Removing `Box` also removes `>>` and `<<` from every lambda term.
> 13. [P3] changelog.d/amp-terms-not-boxes.removed.md:1 Split the restrictions into sentences.
> 14. [P3] docs/adr/2026-12-01-terms-are-not-diagrams.md:138 Use the repository's required ADR status syntax.
> 15. [P3] changelog.d/amp-terms-not-boxes.changed.md:1 `normal_form` does not inline every `Let`: multi-output lets remain intact.
>
> toumix's rulings, relayed by T-aa6d903b: remove `TermBase.to_closed()` ("if we open that door we end up with a method to_monoidal, to_rigid, etc. for no good reason"), keep the ADR line; define `>>` and `<<` on the term classes, `t >> u` is `u << t`, composition as judgements.

- [x] 9: a functor evaluates a term the ar_map gives a box, callable or not, in cat.Functor
- [x] 10: remove TermBase.to_closed, keep the ADR line (toumix)
- [x] 11: reply, no change: binder works with free inputs, u.trace(lambda w: f(a, w)) prints and binds
- [x] 12: t >> u and u << t on closed terms, composition as judgements (toumix)
- [x] 13, 15: split the removed entry into sentences, qualify the inlining of lets
- [ ] 14: ADR status as test/adr.py expects
