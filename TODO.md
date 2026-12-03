> Fix `monoidal.Box.locations` (and `is_central`) for boxes with `args` (bubbles, `peirce.alpha.Cut`, `peirce.beta.Cut`, `feedback.Feedback`, `feedback.Trace`, `closed.monoidal.Curry`, `linear.monoidal.Bang`, `tensor.Elementwise`, etc.) in `rel-int/discopy-next`.
>
> Right now, `monoidal.Box.__init__` sets `self.locations = frozenset(locations)` without including the `locations` of its `args`. So for `f = Box('f', x, x, locations={'io'})`, `f.bubble().locations` is `frozenset()` and `f.bubble().is_central` is `True`, allowing `f.bubble()` and `g.bubble()` (both containing `'io'`) to interchange.
>
> A box's `locations` should be the union of its own `locations` and the `locations` of its `args` (recursively, since `args` are diagrams whose `.locations` already union their boxes).
>
> Watch out for serialization, equality, `repr`, `rebuild`, and `Functor`:
> - If a functor maps an effectful `f` inside `f.bubble()` to a pure box `g`, `F(f.bubble())` should not keep stale `'io'` from `f`.
> - Check `serialised_attrs`, `to_tree`/`from_tree`, `repr`/`eval(repr(...))`, `setoid`, `interchange`, `normal_form`, `dependencies`, `hypergraph`, and `test/cat.py` (which tests every box class).
> - Also check `Sum` (`cat.Sum` / `monoidal.Sum`) if it inherits `Diagram.locations` — verify whether `(f + g).locations` already unions its terms or needs handling too.

- [x] Box.locations unions own and args' locations, fields keep own only
- [x] Functor rebuilds bubbles from own locations
- [x] Sum.locations unions its terms
- [ ] Regression test and changelog fragment
