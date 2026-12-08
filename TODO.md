> daydream6728 (Joseph), in a session, verbatim:
>
> > spawn a new multiplayer thread for addressing #513 and more generally all remaining hasattr(self.cod.ar, …). discussions on #513 indicates that existing work exists on the claude/optimistic-bohr-x29kji branch, start by explaining it to me
>
> and, on the slicing proposed in the thread:
>
> > Yes, start slice 1 with markov, comarkov and biproduct

- [WIP] @T-f537021b-2026-12-08 11:00 `markov.Diagram.cofunction`, `comarkov.Diagram.function` and `biproduct.Diagram.matrix` widen a block per object into one native box, as `symmetric.Diagram.permutation` does since #514
- [WIP] @T-f537021b-2026-12-08 11:00 `markov.Functor`, `comarkov.Functor` and `biproduct.Functor` call that method on their codomain, with no `hasattr(self.cod.ar, ...)`
- [ ] a test that fails on `main`: a functor into a free Markov category sends a cofunction to one box through `cofunction`
- [ ] a `changelog.d/` fragment, every check of CONTRIBUTING.md
