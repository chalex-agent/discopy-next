> # Handoff: review round on `amp/python-rig` (rel-int/discopy-next)
>
> You are the agent in charge of the branch `amp/python-rig`. This is a review round on its head `94b101de`. Follow `RULES.md`:
> - Start a fresh `TODO.md` with this prompt quoted at the top.
> - Use one box per point below, and claim each box before working on it.
> - Merge `main` into the branch; never rebase it.
> - Run `next-checks` before every push.
> - Don't open a PR yet.
>
> ## Context
>
> The branch makes `python.rig.Function` the rig category of Python functions on sums of rows. `@` is the product, `|` is the sum, and `python.additive.Function` is its `Additive` view (see `docs/adr/2026-12-08-python-rig-category.md`). The unit tests and doctests pass. The gap is the open box "enrol `python.rig.Function` in the property matrix":
> - On `main`, the matrix checked 6 `RigCategory` laws on `finset.Function`.
> - On this branch, no category in the matrix checks them. `distributivity_left`, `distributivity_right`, `annihilation` and `plus_identity` are covered by doctests only.
> - `Additive.checked_params()` returns `()`, so the symmetric laws of `|`, the merges and `oplus_trace` are not checked either.
>
> A reviewer wrote the strategy below and ran the matrix with it:
>
> ```
> pytest proptest/test_axioms.py -p no:benchmark -n auto -k python.rig.Function
> ```
>
> Result: 22 failed, 37 passed, 2 skipped. The failures have three causes, listed under "Findings".
>
> ## The strategy (apply first)
>
> ```diff
> --- a/discopy/python/rig.py
> +++ b/discopy/python/rig.py
> @@ class Ty, after `strategy`
> +    @classmethod
> +    def generator_strategy(cls):
> +        """
> +        Generate the sums of one row of one type, ``bool`` or ``None``.
> +
> +        >>> assert len(Ty.generator_strategy().example().inside) == 1
> +        """
> +        from hypothesis import strategies as st
> +        return st.sampled_from((bool, type(None))).map(cls)
> @@ class Function, before `oplus_swap`
> +    @classmethod
> +    def strategy(cls, *, dom=None, cod=None):
> +        """
> +        Generate tabled functions: each point of ``dom``, a row and a value
> +        for each of its types, goes to a point of ``cod`` drawn at random,
> +        rejecting a domain with points and a codomain with none.
> +
> +        >>> f = Function.strategy(dom=Ty(bool), cod=Ty(bool)).example()
> +        >>> assert f(True) in (False, True)
> +        """
> +        from hypothesis import reject, strategies as st
> +
> +        def points(x: Ty) -> list[tuple[int, tuple]]:
> +            return [(tag, xs) for tag, row in enumerate(x.inside)
> +                    for xs in product(*map(values, row.inside))]
> +
> +        @st.composite
> +        def functions(draw):
> +            x, y = (draw(cls.ob.strategy()) if z is None else cls.ob.cast(z)
> +                    for z in (dom, cod))
> +            if points(x) and not points(y):
> +                return reject()
> +            table = {
> +                point: draw(st.sampled_from(points(y))) for point in points(x)}
> +
> +            def inside(*args):
> +                xs, tag = x.split(args)
> +                tag, ys = table[(tag, tuple(xs))]
> +                return y.wrap(ys, tag)
> +            return cls(inside, x, y)
> +        return functions()
> ```
>
> Without `generator_strategy`, every law with an `Atom[C0]` variable raises `NotImplementedError` in `monoidal.List.generator_strategy`.
>
> ## Findings
>
> 1. **`len` and slicing fail on sums (18 laws).** `Ty.__len__` and `__getitem__` read the object's single row, so they raise `Expected one row` on `Ty.zero()` or on any sum of several rows. The trace, currying, `vanishing`, `joining`, `sliding`, `strength` and `tightening` laws all slice objects by counting wires. `swap`, `copy` and `permutation` already work on sums, so the cartesian structure holds there. The traced and closed structure holds on single rows only. That contradicts declaring `TracedCategory` and `ClosedMarkovCategory` on all objects: every abstract class must hold on every object of its instances. **Open decision: ask the human before working on it.**
>    - (a) Define `trace` and `curry` by the traced object rather than by a count of wires. This is an API change in `discopy.abc`.
>    - (b) Keep a closed, cartesian, traced category on single rows, the old product-only `python.multiplicative`. `rig.Function` would then be a cartesian rig category, with a functor including the rows.
>
> 2. **Currying over an empty exponent (5 laws; already on `main`).** `curry(0)` returns the function unchanged, but `exp(base, Ty())` is `Callable[[], tuple[...]]`, not `base`. The failing laws are `currying_eta_*`, `currying_naturality_*` and `currying_symmetry`. Either make `exp(x, Ty())` return `x`, or make `curry(0)` wrap the function. Add a regression test.
>
> 3. **The multiplicative trace is not dinatural (already on `main`).** `fix` iterates from each type's default value until two iterates are equal. That is not a Conway fixed-point operator. Counterexample:
>    ```python
>    B = Ty(bool)
>    f = Function(lambda m: (m, not m), B, B @ B)
>    g = Function(lambda n: not n, B, B)
>    assert (f >> B @ g).trace()() is False
>    assert (g >> f).trace()() is True   # trace_dinaturality_right fails
>    ```
>    `fix` and `oplus_trace` also loop forever when the iteration cycles. On finite types, Brent's cycle detection finds the cycle using equality alone, without hashing. When a detected divergence is treated as a value ⊥ in `Extensional` equations, `trace_iteration_*` and `joining` fail as well. Choose one:
>    - restate `trace_dinaturality_*`, `trace_iteration_*` and `joining` as broken on `rig.Function`, giving this reason (see how `testable` declares broken laws);
>    - drop `TracedCategory` on `@`.
>
>    Either way, raise a clear error on a detected cycle instead of looping. `oplus_trace`, iteration on the tag, is the usual trace and should be kept.
>
> 4. **Check the additive view too.** Once `Function` has a strategy, give `Additive[Function]` a strategy (wrap `Function.strategy`) and non-empty `checked_params`. That checks the symmetric laws of `|`, `merge` and `oplus_trace`.
>
> 5. **Small point.** `AdditiveComarkov`'s merge forgets the tag, which is natural, so its one instance is cocartesian. A planned `CocartesianCategory` (axioms only: merge and noise natural, moved out of `BiproductCategory`) would be its parent. Don't add it in this branch: just leave a note in the ADR's Consequences.
>

(review round on 94b101de, handed over by daydream6728 on 2026-12-08)

> Go with (a): trace and curry by object

(daydream6728, 2026-12-08, ruling finding 1)

- [WIP] @T-fa2f5638-2026-12-08 13:12 apply the strategy patch; run the matrix on `python.rig.Function`
- [WIP] @T-fa2f5638-2026-12-08 13:12 finding 1 (a): trace and curry by the traced object, `trace(mem=)`, `curry(exponent=)` and `uncurry(exponent=)` in the laws of `abc`, implemented on sums in `python.rig`
- [ ] finding 2: fix `curry(0)` or `exp`, with a regression test
- [ ] finding 3: detect cycles in `fix`, restate the broken trace laws
- [ ] finding 4: put `Additive[Function]` in the property matrix
- [ ] finding 5: note `CocartesianCategory` in the ADR's Consequences
- [ ] file findings 2 and 3 as issues (they are on `main` too), and the follow-up for product-first `finset.Function`, `Dims` and `Nat` rigs
- [ ] update the ADR, the changelog fragment and the docs; run `next-checks` and the property cells of `python.rig`
