> Create the new top-level subpackage `discopy.montague` in `rel-int/discopy-next` implementing Montague semantics as a functor from Lambek/CCG syntax (`lambek.abstract` / `lambek.categorial` / `bobcat`) into higher-order logic formulae (`discopy.peirce.formula`), reproducing *"Thetis loves a mortal"* and the classic scope & de re / de dicto ambiguities.
>
> Context (all already merged on `main`):
> - `discopy.peirce.formula` (#958) provides `Sort`, `Prop`, `Syntax` (a closed Markov diagram category on `Sort`), `Formula` (`closed.markov.TermBase`), `Top`, `Bottom`, `Not`, `And`, `Or`, `Implies`, `Iff`, `Forall`, `Exists`, `Eq`, dunders (`~`, `&`, `|`, `^`, `<=`, `>=`, curried `R(x, y)`, callable-to-lambda), `normal_form()`, `to_latex()`, `_repr_latex_()`, `eval(model)`, `to_diagram()`, and `Formula.from_diagram()`.
> - `lambek.abstract.Lexicon(..., cod=peirce.formula.Syntax)` already maps `abstract.Term` straight into `peirce.formula.Formula`!
> - `lambek.abstract.Diagram.from_categorial(d).to_term()` works on categorial/Bobcat parse trees (#952).
> - Use `@category` (not `@factory`, #953).
>
> Requirements for `discopy/montague/` (exported in `discopy/__init__.py` and documented in `docs/api/`):
> 1. **Standard Montague semantic types & combinators:**
>    - `E = Sort("E")`, `Prop`, `Predicate = E >> Prop`, `Quantifier = Predicate >> Prop`.
>    - Clean, reusable lexical combinator helpers (e.g. `proper_noun`, `common_noun`, `adjective`, `determiner`, `intransitive_verb`, `transitive_verb` with `scope="surface"` / `"inverse"`, `intensional_verb` with `reading="de_re"` / `"de_dicto"`, `copula`, `negation`, `coordinator`, `relative_pronoun`).
>    - Standard closed-class English defaults: `a`/`an`/`some`, `every`/`all`, `no`, `the`, `not`, `is`/`are`/`was`/`were`, `and`, `or`, `who`/`that`/`which`, plus intensional `seeks` expanded to `wants` to `find` (`wants : E >> (Prop >> Prop)`, `find : E >> (E >> Prop)`).
> 2. **`Lexicon` (subclassing `lambek.abstract.Lexicon` with `cod = peirce.formula.Syntax`):**
>    - Default `ob_map` mapping standard CCG/Lambek syntactic atoms (`S`, `N`, `NP`, `PP` and lowercase `s`, `n`, `p`, `np` as appropriate) to `Prop`, `Predicate`, `Quantifier`, etc.
>    - **Accepts everything from both Bobcat and SPINDLE:**
>      - `abstract.Term` (e.g. SPINDLE's `net.to_term()`),
>      - `abstract.Diagram`,
>      - `categorial.Diagram` (e.g. Bobcat's `parser(sentence)` / `tree2diagram(...)`, auto-converted via `abstract.Diagram.from_categorial`),
>      - `categorial.TermBase` (via `.to_abstract()`),
>      - `bobcat.Derivation` (or its `to_tree()` dict — without importing `torch` at module import time!).
>    - **Type-driven open-class fallback** for any content word not explicitly in `ar_map`, so arbitrary sentences parsed by Bobcat or SPINDLE immediately map to well-typed `peirce.formula.Formula`s:
>      - `NP` -> proper noun `λP. P(E(word))`
>      - `N` -> unary predicate `(E >> Prop)(word)`
>      - `N >> N` -> intersective adjective `λP x. word(x) & P(x)`
>      - `NP >> S` -> intransitive verb `λS. S(λx. word(x))`
>      - `NP >> (NP >> S)` -> transitive verb with configurable `scope` (`"surface"` = subject-wide `λO S. S(λx. O(λy. V(x, y)))`, `"inverse"` = object-wide `λO S. O(λy. S(λx. V(x, y)))`)
>      - Any other type -> fresh constant of the mapped semantic type.
>    - Support a `readings(...)` method (or helper) that produces the distinct normalised `Formula` readings under scope ambiguity (surface vs inverse) and intensional de re / de dicto ambiguity!
> 3. **Derivation tree visualisation reproducing *"Thetis loves a mortal"*:**
>    - Provide a clean way to annotate a parse derivation tree (from a `bobcat.Derivation` / depccg tree dict) with the semantic `Formula` (normalised, rendered via `to_latex()`) at every node bottom-up and draw it (e.g. via matplotlib / `discopy.drawing` or a dedicated `Tree.draw(...)` / `draw_derivation(...)` method), reproducing the ACT 2019 *"Thetis loves a mortal"* diagram (`Thetis`, `loves`, `a`, `mortal` -> `NP'`, `VP'`, `S' = ∃z. mortal(z) ∧ loves(Thetis, z)`).
>    - Also show its compiled `peirce.beta.Diagram` (via `.to_diagram()`), and verify both the formula and the diagram in `peirce.beta.Model`!
> 4. **All required classic examples in docstrings & tests (`test/montague/`):**
>    - **"Thetis loves a mortal"**: derivation tree (with doctest SVG if appropriate), normalised `Formula`, LaTeX, `peirce.beta.Diagram`, and `Model` evaluation.
>    - **Quantifier scope ambiguity:**
>      - *"Every student read a book"*:
>        - inverse / object-wide: `∃y. book(y) ∧ ∀x. student(x) ≤ read(x, y)` (one book read by all students)
>        - surface / subject-wide: `∀x. student(x) ≤ ∃y. book(y) ∧ read(x, y)` (possibly different book per student)
>      - *"Every woman married a man"*:
>        - surface / subject-wide: `∀x. woman(x) ≤ ∃y. man(y) ∧ married(x, y)` (one man per woman)
>        - inverse / object-wide: `∃y. man(y) ∧ ∀x. woman(x) ≤ married(x, y)` (one man for all women)
>      - Compile both readings to `peirce.beta.Diagram`s, verify in `peirce.beta.Model` that a finite 2-element model distinguishes them, and verify `M(object_wide) <= M(subject_wide)`!
>    - **De re / de dicto ambiguity (*"John seeks a unicorn"* with `seeks` expanded to `wants` to `find`):**
>      - `wants : E >> (Prop >> Prop)`, `find : E >> (E >> Prop)`:
>      - **de re:** `∃y. unicorn(y) ∧ wants(John, find(John, y))` (asserts a unicorn exists),
>      - **de dicto:** `wants(John, ∃y. unicorn(y) ∧ find(John, y))` (does NOT assert a unicorn exists — only that John wants there to be one he finds).
>      - Verify in a `peirce.beta.Model` (via `Formula.eval(model)` AND `to_diagram()`) where `unicorn` is empty/all-False on 2 elements: de re evaluates to `False`, while de dicto can evaluate to `True`!
>    - **Montague examples from `arxiv:2311.17813`:** *"Alice kills a mortal"*, *"Every big man sleeps"*, *"No man is an island"*, evaluated via `to_diagram()` + `beta.Model` and checked against direct Python truth predicates.
>    - **Open-vocabulary Bobcat & SPINDLE compatibility tests:** test realistic CCG derivation trees (with features like `S[dcl]`, `S[dcl]\NP`, `(S[dcl]\NP)/NP`, `NP/N`, `N/N`) AND `lambek.abstract.Term`s (like SPINDLE outputs), without requiring `torch` or pretrained weights.
>
> Follow `RULES.md` (start with `TODO.md`, commit and push to a branch, open a PR, delete `TODO.md` when done, add a `changelog.d/` fragment, check `docs/api/` and `test/api_names.py`, run `pflake8`, `ruff`, `ty`, `vulture`, `doctest_coverage.py`, `pytest`, handle CI and cubic review, and merge when green and approved).
>
> Do the work yourself and do not create another thread. When finished, use `send_thread_message` to report the PR URL, merge status, and any rendered SVG paths or exact output examples to `T-2dac708e-9f80-4af8-8397-d5611c475d2e`.

- [x] Types E, Predicate, Quantifier and the lexical combinators, closed-class English defaults
- [x] Lexicon: default ob_map, every input of Bobcat and SPINDLE, type-driven open class, readings
- [x] Tree: a derivation annotated with its formulas, drawn, Thetis loves a mortal with its beta diagram and model
- [x] Classic examples in docstrings and test/montague/: scope, de re / de dicto, arXiv:2311.17813, open vocabulary
- [x] Export, docs/api, changelog.d fragment, checks of CONTRIBUTING (pflake8, ruff, ty, vulture, doctest coverage, pytest)
- [WIP] @T-f7550135-2026-12-04 14:59 PR, CI, cubic review, merge
- [WIP] @T-f7550135-2026-12-04 15:13 toumix: draw the derivation with DisCoPy too (Tree.to_diagram)
- [WIP] @T-f7550135-2026-12-04 15:13 toumix: print a quantifier with its binder, E.exists(lambda z: ...)
- [WIP] @T-f7550135-2026-12-04 15:13 toumix: will and do as higher-order constants, not the identity
