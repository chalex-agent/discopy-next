> daydream6728 (Joseph), in a session, verbatim:
>
> > spawn a new multiplayer thread for addressing #513 and more generally all remaining hasattr(self.cod.ar, …). discussions on #513 indicates that existing work exists on the claude/optimistic-bohr-x29kji branch, start by explaining it to me
>
> and, on slice 2 of the slicing proposed there:
>
> > Yes, start slice 2 and keep the delay check, ask about it on the PR

- [WIP] @T-f537021b-2026-12-08 12:27 the feedback functors of `feedback/cat.py` and `feedback/__init__.py` drop the probes their `requires` implies (`wait`, the category's `delay`) and send a trace by `issubclass(cod, TracedCategory)`
- [WIP] @T-f537021b-2026-12-08 12:27 `dataflow.symmetric.Functor` sends heads, tails and followed-bys by `issubclass(cod, DataflowCategory)`, and `stream.Stream` declares `DataflowCategory`, any law it breaks declared `failing` with its reason
- [ ] ask on the PR whether the check that the codomain overrides `delay` stays, as Joseph asked
- [ ] a test that fails on `main`, a `changelog.d/` fragment, every check of CONTRIBUTING.md
