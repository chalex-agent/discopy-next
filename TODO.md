> Clean up and fix the foundation of `discopy.peirce.alpha` and `discopy.peirce.beta` in `rel-int/discopy-next` (keep `Cut` as the class name; breaking changes are fine with no deprecation aliases).
>
> Specific issues to fix:
> 1. **`Cut` as a `Factory` slot on `Diagram`:** Declare `Cut` with `@Diagram.factory` on `alpha.Diagram` and `@Diagram.extend` on `beta.Diagram`, and have `Diagram.bubble` call `self.Cut(self, *args, **params)` (not hardcoded `alpha.Cut`/`beta.Cut`) so subclassing `beta.Diagram` (e.g. for `peirce.gamma`) works under strict `Ty.cast`.
> 2. **`Cut.__str__` and `str_transparency`:** Currently `str(~p)` prints `(p).bubble(dom=Ty.id(white), cod=Ty.id(white))` which raises `AxiomError` when `eval`ed because `p` is white inside white. Make `str(~p)` / `str(~R)` print `~p` / `~R` when `dom` and `cod` are the default negative boundaries (and valid `Cut(...)` otherwise), so `eval(str(x)) == x` holds.
> 3. **Coloured empty types and `alpha.Ty`:**
>    - Currently `beta.Ty()` has `dom=None, cod=None`, so `beta.Box('b', beta.Ty(), beta.Ty())` has `colour=None`, crashes on `~b` and `b @ R`, and silently gets negated in `alpha.Model.__call__` because `diagram.colour == white` is `False`! Make empty `beta.Ty()` default to `white` (or ensure `peirce` types always carry `white` or `black`, and make `Model.__call__` explicitly check `white` vs `black` and raise on anything else).
>    - Restrict `alpha.Ty` so it only holds the empty type of `white` or `black` (no wires), or check how `test/cat.py`'s `EXAMPLES` interacts with `alpha.Cut` (update `test/cat.py` if needed).
> 4. **Avoid redundant nested cuts in black regions:**
>    - Currently `pb | qb` in a black region wraps in 4 layers of cuts (`~(~pb & ~qb)`), even though in `alpha` black tensor `pb @ qb` is disjunction (0 cuts) and in `beta` black spiders `self.spiders(1, 2, self.dom) >> self @ other >> self.spiders(2, 1, self.cod)` is disjunction (0 cuts).
>    - In `alpha.Diagram`, `par` and `relative_sum` in black currently do `(self.negative() @ other.negative()).negative()` and `(self.negative() >> other.negative()).negative()` — that is just `self @ other` and `self >> other` (0 cuts, 0 functor traversals). And `negative_functor()` currently allocates a fresh `Functor` inside `ar_map` for every box — reuse the functor!
> 5. **`Cut` serialisation & constructor hygiene (ADR `2026-11-30`):**
>    - Clean up `Cut.to_tree()` (currently emits both `args` and `arg`), `Cut.serialised_attrs`, and check `Cut(R.negative(), is_dagger=True)` vs `(~R).dagger()`.
>    - Remove unused `beta.Box.flags()` if nothing outside its doctest needs it, remove stale `beta.Ty.Constant = None` workaround (since `#643` fixed coloured constants), and remove the unused `ty: ignore` at `discopy/peirce/alpha.py:320`.
> 6. **Vulture whitelist & `proptest`:**
>    - Remove the 67 `peirce.beta.Model` entries from `.github/vulture_whitelist.py` (check why vulture flags them: `inclusion`/`equality` wrap `@axiom` dynamically, hiding `@axiom` from vulture's `ignore_decorators = ["@axiom"]`; declaring them cleanly or using `@axiom` directly clears the whitelist). Also double-check `black_copy_counit` vs `black_speciality` against Fig. 3 & Fig. 9 of `BonchiEtAl24` (arXiv:2401.07055) to make sure no axiom is duplicated or dropped.
>    - Add coloured strategies for `alpha.Ty`, `alpha.Diagram`, `beta.Ty`, `beta.Diagram` so they are enrolled in `proptest/` (check `proptest/ -k peirce -rsxX`), and improve doctest coverage on `alpha.py` and `beta.py`.
>
> Follow `RULES.md` (start with `TODO.md`, commit and push to a branch, open a PR, delete `TODO.md` when done, add a `changelog.d/` fragment, run checks from `CONTRIBUTING.md`, handle CI and cubic review, and merge when green and approved).
>
> Do the work yourself and do not create another thread. When finished, use `send_thread_message` to report the PR URL, merge status, and any blockers to `T-2dac708e-9f80-4af8-8397-d5611c475d2e`.

- [WIP] @T-01a24090-2026-12-04 10:37 Cut as a Factory of alpha.Diagram, extended by beta.Diagram; bubble calls self.Cut
- [WIP] @T-01a24090-2026-12-04 10:37 str(~p) prints ~p on default boundaries, Cut(...) otherwise; str_transparency holds
- [WIP] @T-01a24090-2026-12-04 10:37 Empty peirce types carry white or black; Model.__call__ raises on any other colour; alpha.Ty restricted or test/cat.py EXAMPLES checked
- [WIP] @T-01a24090-2026-12-04 10:37 No redundant cuts in black: & | relative_sum par in either colour with the fewest cuts; negative_functor reuses one functor
- [WIP] @T-01a24090-2026-12-04 10:38 Cut to_tree without arg, serialised_attrs cleaned, dagger checked; drop beta.Box.flags, Ty.Constant = None and the stale ty: ignore
- [ ] beta.Model axioms declared so vulture sees @axiom; whitelist entries removed; black_copy_counit vs black_speciality checked against Fig. 3 and Fig. 9
- [ ] Coloured strategies for alpha/beta Ty and Diagram, enrolled in proptest; doctest coverage of alpha.py and beta.py
- [ ] changelog.d fragment, CONTRIBUTING checks, PR, CI, cubic review, merge
