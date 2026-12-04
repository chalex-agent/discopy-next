> Rename the `discopy.utils.factory` decorator (and its re-export `discopy.cat.factory`) to `category` (`@category`) across `rel-int/discopy-next`, with no deprecation alias (standing ruling: breaking changes are fine with no deprecation aliases).
>
> Motivation: `Diagram.factory` (the `Factory` generator-slot decorator from `discopy.testable.FreeCategory.factory`) is the meaningful "factory" decorator, whereas `discopy.utils.factory` is only used to mark the top-level class of a category (`cls.ar = cls`). Renaming it to `@category` removes the naming collision.
>
> Scope:
> - Rename `def factory(cls)` in `discopy/utils.py` to `def category(cls)`, update its docstring and `discopy/cat.py` re-export, and update every import, decorator usage (`@factory` -> `@category`), docstring, test, notebook, and doc reference across `discopy/`, `test/`, `proptest/`, `benchmark/`, `docs/`, `README.md`, `CONTRIBUTING.md`.
> - Do NOT rename `FreeCategory.factory` (`@Diagram.factory`, `@Ty.factory`, `Factory`, `factory_name`, `factory_key`), `testable.Factory`, or local helper functions unrelated to the decorator (e.g. `quantum/circuit.py:970`).
> - Follow `RULES.md` (start with `TODO.md`, commit and push to a branch, open a PR, delete `TODO.md` when done, add a `changelog.d/` fragment, run checks from `CONTRIBUTING.md`, handle CI and cubic review, and merge when green and approved).

- [WIP] @T-2fe9daf6-2026-12-04 10:21 Rename utils.factory to utils.category, its docstring and the cat re-export, no alias
- [WIP] @T-2fe9daf6-2026-12-04 10:21 Every import, @factory, docstring, test, notebook and doc reference in discopy/, test/, proptest/, benchmark/, docs/, README.md, CONTRIBUTING.md
- [ ] changelog.d fragment
- [ ] Checks of CONTRIBUTING.md's Run the unit tests
