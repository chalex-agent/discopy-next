> Ruling from toumix, live in https://ampcode.com/threads/T-00fe516b-4f45-4185-9cfb-5d74b9eb0045. I asked: "Should casting between levels be removed altogether?" He answered:
>
> > yes let's be as strict as possible, same reason why functors into a codmain without the appropriate structure should raise
>
> So all eight places where types of two levels meet go: `Ty.cast` and the level promotion in `Ty.tensor`, `Box.cast_ob`, `Layer.normalise`/`Layer.level`, `Diagram.__setstate__`'s cast of pre-#679 pickles, the cast in `cat.Functor.__call__`, the casts in the Hypergraph and CMap constructors, `closed.monoidal.Ty.cast_wire`, and `planegraph`'s permutation box. Each one raises a TypeError naming both levels instead. Moving between levels is done explicitly, by a functor or a method such as `to_ribbon`. Pickles and trees that relied on the casts stop loading, which is the same call as box 19.
>
> The same strictness applies to dispatch: a functor whose codomain lacks the level of a generator's rule raises, instead of falling back to `ar_map`. Check whether #763's level dispatch already does this, and make it raise if not.
>
> Where: do it in its own pull request based on amp/generators, so #763 doesn't grow, and box 18 (Exp and Product as factories) stays on #763. It merges after #763 merges, or into it if toumix prefers. Add an ADR (it supersedes the mixing parts of ADR 0008) and a changelog entry under Changed.

- [x] Ty.cast reads no type of another level, and Ty.tensor promotes none
- [x] Box.cast_ob, Layer.normalise and Layer.level cast nothing
- [x] Diagram.__setstate__, cat.Functor.__call__, the Hypergraph and CMap constructors cast nothing
- [x] closed.monoidal.Ty.cast_wire and planegraph's permutation box mix no levels
- [x] A functor into a codomain without the level of a generator's rule raises
- [x] Tests, doctests and notebooks that relied on a cast move between levels explicitly
- [x] ADR superseding the mixing of ADR 2026-11-21, changelog under Changed
- [ ] Pull request onto amp/generators, CI green
