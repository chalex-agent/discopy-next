> cubic-dev-ai review of 7f564d8 (https://github.com/rel-int/discopy-next/pull/763#pullrequestreview-6175193004):
>
> > discopy/closed/monoidal.py:649 — P1: Mapping an application term to a Hypergraph now calls `other.eval(self)`, but `Application.eval` then requires `functor.cod.ev`, which Hypergraph does not implement. Preserve the Hypergraph path by mapping `other.eval()` rather than evaluating the term with that functor.
>
> > changelog.d/amp-generators.project.md:3 — P2: This entry overstates the timeout change: pull-request runs still have a 30-minute limit, while only pushes and manual full-matrix runs use 45 minutes. Qualify the entry so release notes do not imply that pull-request budgets changed.
>
> > discopy/closed/symmetric.py:128 — P2: `to_drawing` bypasses level-aware functor dispatch for subclasses of `Diagram`. Use the instance's factory so generated or extended functors for custom diagram levels are selected when drawing them.

- [x] discopy/closed/monoidal.py:649 a term mapped to a Hypergraph evaluates to a diagram first
- [WIP] @T-6271be71-c7d7-4ae7-bf06-85bc2b06ce22-2026-12-03 18:07 changelog.d/amp-generators.project.md:3 qualify the proptest timeout: 45 minutes on main and dispatch, 30 on pull requests
- [WIP] @T-6271be71-c7d7-4ae7-bf06-85bc2b06ce22-2026-12-03 18:07 discopy/closed/symmetric.py:128 to_drawing uses the Functor of its own level
