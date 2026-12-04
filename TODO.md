> toumix's ruling on the open-binder slide (via https://ampcode.com/threads/T-01a23c31-793a-747c-aa96-67f2b403b64d):
>
> > no stream law, and no "documented only". The free variables are always bound by an enclosing kappa, so fix the order there: when `canonical_form` lambda-lifts a feedback binder (its captured variables become extra inputs, `dom=...`, applied to them), lift them in the order the enclosing kappa binds them, not in their order of occurrence in the binder's body. Then `t` and `t.slide(p)` both lift as `lambda a, b, c, d: ... (a, b)` and the slide reads back with `==`, under an outer kappa, so the slide law holds on the nose on closed terms. If a binder captures variables bound by different enclosing kappas or lets, order them outermost binder first, then by position in that binder. Add the open example as a test or doctest, take #924 out of draft once CI is green.

- [x] A kappa lifts the feedback binders in its body over the variables they capture in binder order, outermost first, for eval and canonical_form alike
- [ ] The open example as a test: every slide of a binder under a kappa has one canonical form and reads back with ==
- [ ] Docs of FeedbackTerm.close, canonical_form and the changelog fragment say so
