> Implement `Formula` (as a `closed.markov.TermBase` subclass, supporting propositional, first-order, and higher-order logic) and bidirectional translation `Formula <-> Diagram` (`formula.to_diagram()` and `diagram.to_formula()`) in `discopy.peirce.alpha` and `discopy.peirce.beta` on `rel-int/discopy-next`.
>
> Context and design decisions (agreed with toumix):
> - Use `@category` (renamed from `@factory` in #953) and `testable.Sortable` (split from `Serialisable` in #952).
> - `peirce.alpha` and `peirce.beta` foundation cleanup (#954) is already on `main`.
> - **Important type hierarchy note:** `peirce.beta.Ty` subclasses `frobenius.Ty` (which is compact closed, so `x >> Prop` collapses to `x @ Prop`), and `peirce.alpha.Ty` only holds the empty coloured region type. Therefore, `Formula` needs its own `closed.markov.Ty` subclass (e.g. `Sort` or `FormulaTy`, with `Prop = Sort("Prop")` or similar — choose a clean DisCoPy name that doesn't collide with diagram `Ty`, and keep `Sort` / `Prop` intuitive for users, e.g. `E = Sort("E")` or `X = Sort("X")`, where `X >> Prop` and `(X >> Prop) >> Prop` are genuine `closed.markov.Exp` exponentials, just like `lambek.abstract.Ty`!). Let `alpha` define the base `Sort`/`Prop`/`Formula` and `beta` extend them so `beta` formulas subclass `alpha` formulas (or share one clean `Sort`/`Formula` hierarchy across `alpha` and `beta`).
> - **Keep `diagram.to_formula()` separate from `diagram.to_term()`:** `beta.Diagram.to_term()` stays inherited from `frobenius`. Add `to_formula()` on `alpha.Diagram` and `beta.Diagram` (and `Formula.from_diagram`).
>
> Requirements for `Formula` (`closed.markov.TermBase`):
> 1. **Connectives & quantifiers (uppercase constants):**
>    - `peirce.alpha`: `Prop`, `Top`, `Bottom : Prop`, `Not : Prop >> Prop`, `And`, `Or`, `Implies`, `Iff : Prop >> (Prop >> Prop)`.
>    - `peirce.beta`: adds `Forall(T)`, `Exists(T) : (T >> Prop) >> Prop` for **any** type `T` (so higher-order logic like `Forall(X >> Prop)(lambda P: Exists(X)(lambda x: P(x)))` works right away — `peirce.gamma` will only add modal logic later), and `Eq(X) : X >> (X >> Prop)` (with `Eq(x, y)` sugar inferring `X = x.cod`, while `Eq(X)` returns the constant `X >> (X >> Prop)`).
>    - Also support `T.forall(lambda x: ...)` and `T.exists(lambda x: ...)` on the formula type `T` as sugar for `Forall(T)(lambda x: ...)` and `Exists(T)(lambda x: ...)`, and multi-variable `Forall(X, Y)(lambda x, y: ...)` / `Exists(X, Y)(lambda x, y: ...)` desugaring to nested quantifiers.
> 2. **Dunders & syntax sugar (every sugar produces the exact same canonical term as applying the constant):**
>    - `~p` -> `Not(p)`
>    - `p & q` -> `And(p)(q)`
>    - `p | q` -> `Or(p)(q)`
>    - `p ^ q` -> `Not(Iff(p)(q))` (or `Xor` — keep canonical!)
>    - `p <= q` -> `Implies(p)(q)` and `p >= q` -> `Implies(q)(p)` (override `__le__`/`__ge__` from `Sortable`, and **explicitly document Python's chained-comparison caveat**: `a <= b <= c` evaluates `(a <= b) and (b <= c)` in Python).
>    - **Do NOT overload `__eq__` or `__bool__`:** `==` stays syntactic equality on `TermBase` (so dicts, sets, `freevars`, `Substitution`, and tests work cleanly), and no tautology computation in `__bool__`.
>    - Curried multi-argument application: `R(x, y)` -> `R(x)(y)`.
>    - Callable-to-lambda sugar on quantifiers (and higher-order functions accepting `T >> ...`): `Forall(T)(lambda x: ...)` wraps the Python lambda into a `Lambda` (`T(lambda x: ...).nested()` — watch out for `#837`'s `Kappa`/`Lambda` rule!).
>    - Make sure `beta_reduce` / `normal_form` works cleanly on `Formula` terms (essential for Montague semantics in the next PR, where lexicons apply higher-order lambda terms and call `.normal_form()`!).
> 3. **Printing & LaTeX:**
>    - `str(f)` must evaluate back as valid Python (`eval(str(f)) == f`, satisfying `str_transparency`), using clean readable Python syntax (e.g. `p & ~q`, `p <= q`, `Forall(X)(lambda x: R(x, x))` or similar — check `atoms()` so `str_transparency` passes in `proptest`).
>    - `_repr_latex_(self)` (and a `to_latex()` helper if helpful) rendering textbook math notation, e.g. `$\forall x.\, R(x, x) \wedge \neg S(x)$`, `$\exists y.\, \mathrm{mortal}(y) \wedge \mathrm{loves}(y, \mathrm{Thetis})$`, `$\to$`, `$\leftrightarrow$`, `$\top$`, `$\bot$`, `$=$`.
> 4. **Bidirectional translation `Formula <-> Diagram`:**
>    - `formula.to_diagram(dom=..., cod=...)` compiles:
>      - `alpha.Formula` -> `alpha.Diagram` (`unit -> unit`)
>      - first-order `beta.Formula` -> `beta.Diagram` (defaulting to `dom=freevars_ty, cod=unit`, with optional split into `dom`/`cod` wires, using white `>>`/`@`/spiders for `Exists`/`And`/`Eq`, `Cut` (`~`) for `Not`, and clean black-region / De Morgan forms for `Forall`/`Or`/`Implies`).
>      - higher-order `beta.Formula` -> finite two-sorted `beta.Diagram` via powerset sorts `P(T)` (dimension `2 ** dim(T)`) and membership boxes `In(T)` (as sketched in issue #628), OR direct higher-order evaluation in `formula.eval(model)` + `to_diagram()` supporting both first-order and finite higher-order (up to order 2–3 on small sets of 1–3 elements).
>    - `diagram.to_formula()` on `alpha.Diagram` and `beta.Diagram`:
>      - Reads an existential graph (`alpha.Diagram` or `beta.Diagram`, including cuts, white/black regions, spiders, swaps, cups, caps, boxes) back into a standard logical `Formula`!
>      - Check semantic round-trip: for every model `M`, `M(d.to_formula().to_diagram(dom=d.dom, cod=d.cod)) == M(d)` (for white diagrams; handle black diagrams too!).
> 5. **Direct semantic evaluation `formula.eval(model)` & property tests:**
>    - Direct Python/boolean evaluation `formula.eval(model)` as an independent oracle (supporting arbitrary finite higher-order types up to order 3 as well as propositional and first-order formulas).
>    - Property tests (and unit tests in `test/peirce/alpha.py` and `test/peirce/beta.py`) verifying:
>      - `Model(f.to_diagram()) == f.eval(model)` on Hypothesis-generated `alpha` and `beta` formulas (including higher-order up to order 2–3 on 1–3 elements),
>      - `Model(d.to_formula().to_diagram(...)) == Model(d)` on Hypothesis-generated `alpha` and `beta` diagrams,
>      - `eval(repr(f)) == f`, `eval(str(f)) == f`, `_repr_latex_()` outputs, and every dunder row.
>    - Ensure `doctest_coverage.py` is clean, `pflake8`, `ruff`, `ty`, `vulture`, `pytest`, and `proptest -k peirce` are all green.
>
> Follow `RULES.md` (start with `TODO.md`, commit and push to a branch, open a PR, delete `TODO.md` when done, add a `changelog.d/` fragment, run checks from `CONTRIBUTING.md`, handle CI and cubic review, and merge when green and approved).
>
> Do the work yourself and do not create another thread. When finished, use `send_thread_message` to report the PR URL, merge status, exported API summary (exact class/function names so we can build `discopy.montague` cleanly on top of it), and any blockers to `T-2dac708e-9f80-4af8-8397-d5611c475d2e`.

- [x] alpha: Sort, Prop, Formula (closed.markov.TermBase), Top, Bottom, Not, And, Or, Implies, Iff, the dunders, str and LaTeX
- [WIP] @T-46e82c73-2026-12-04 13:19 beta: Forall(T), Exists(T) for any T, Eq(X), T.forall/T.exists, multi-variable quantifiers
- [ ] eval(model): direct evaluation, finite higher order up to order 3
- [ ] to_diagram: alpha, first-order beta, higher order through P(T) and In(T)
- [ ] to_formula on alpha.Diagram and beta.Diagram, Formula.from_diagram, semantic round trip
- [ ] tests: unit tests, Hypothesis agreement properties, proptest -k peirce
- [ ] changelog.d fragment, CONTRIBUTING checks, PR, CI, cubic review, merge
