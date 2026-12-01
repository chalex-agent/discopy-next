> Review round 2, cubic-dev-ai on bcaf24a2 (5 findings), and the lint job on bcaf24a2:
>
> > vulture: discopy/abc.py:494: unused function 'nil' (60% confidence)
>
> > discopy/scalar.py:136 thread-root-id=4758539741
> > P2: `Natural` accepts negative and non-integral values, so arithmetic can return values that are not natural numbers. Validate with `operator.index` and reject negatives, as `abc.Nat` does.
> >
> > discopy/optyx/core/path.py:221 thread-root-id=4758539659
> > P2: Ordered term lists still satisfy associativity, and the empty sum is a unit. Composition also distributes over concatenation, so mark only commutativity inapplicable.
> >
> > docs/adr/2026-11-30-rigs-and-polynomial-functors.md:164 thread-root-id=4758539765
> > P3: The Status section should name the issue or pull request that carries this ADR out, as `docs/adr/index.md` requires until the change merges. Replace the generic "the pull requests that carry it out" wording with a link to this PR or its tracking issue.
> >
> > changelog.d/amp-rigs.changed.md:2 thread-root-id=4758539706
> > P2: The entry is ambiguous: "is ... with no alias" can be read as a rename that keeps `direct_sum` working. State the change directly, e.g. "`hopf.Representation.direct_sum` is removed; use `Representation.oplus(*reps)`, also written `e | m`." The same applies to the `CQ` line: say `CQ.__add__` is removed and that `@` is the only way to tensor.
> >
> > discopy/scalar.py:155 thread-root-id=4758539779
> > P3: `repr(Tropical.zero())` prints `Tropical(value=inf)`, which `eval` cannot read back without `inf` in scope. This breaks the repo's `eval(repr(x)) == x` rule. Either override `__repr__` for the infinite value or accept the deviation explicitly.
> >

- [WIP] @T-8b7f6b9f-2026-12-01 17:58 vulture: @rule counts as used, as @axiom does (lint)
- [WIP] @T-8b7f6b9f-2026-12-01 17:58 scalar: Natural refuses non-naturals, a transparent repr for infinite values (threads 4758539741, 4758539779)
- [WIP] @T-8b7f6b9f-2026-12-01 17:58 path.Matrix: only sum_commutativity and sum_unitality inapplicable (thread 4758539659)
- [WIP] @T-8b7f6b9f-2026-12-01 17:58 ADR status names #815, changelog.changed says what is removed (threads 4758539765, 4758539706)
