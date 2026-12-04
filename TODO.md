> Implement Peirce's existential graph proof rules as `Rewrite` steps (`discopy.rewrite.Step` / `Rewrite[Diagram]`) for `discopy.peirce.alpha` and `discopy.peirce.beta` in `rel-int/discopy-next`, open a PR, get CI and cubic green, and merge into `main`.
>
> ### Mathematical & DisCoPy design
>
> Follow `discopy/rewrite.py` (`Rewrite`, `Layer`, `Step`) and existing `Step` subclasses like `monoidal.Interchange` and `rigid.Unsnake`:
>
> 1. **Module-level `Rewrite` and `Step` classes** on `peirce.alpha` (and lifted/generalised to `peirce.beta`, where `beta.Diagram` subclasses `alpha.Diagram` and `frobenius.Diagram`):
>    - `alpha.Rewrite = rewrite.Rewrite[alpha.Diagram]` and `beta.Rewrite = rewrite.Rewrite[beta.Diagram]` (matching `monoidal.Rewrite`, `braided.Rewrite`, `rigid.Rewrite`).
>    - Core Peirce existential graph rules as `rewrite.Step` subclasses:
>      - **`DoubleCut(diagram, *, is_dagger=False)`**: `~~diagram -> diagram` (and its dagger `diagram -> ~~diagram`). Reversible (`M(dom) == M(cod)` in every model), valid in both `white` and `black` regions. Note: since `~d` is `Cut(d.negative())`, `~~d` is `Cut(Cut(d, ...), ...)` — make sure colours and boundaries match cleanly for arbitrary `dom`/`cod` in `beta` as well as scalar `alpha` diagrams.
>      - **`Erase(diagram)`** (white / even region only, directed `M(dom) <= M(cod)`): erasing a diagram in a white region (`diagram -> top`, where `top` is `Id(white)` in `alpha` and `discard @ start` / top relation `Spider(len(dom), 0) >> Spider(0, len(cod))` in `beta`; or erasing a conjunct `d & e -> d` / scalar `d -> Id(white)`). Check what's cleanest and composes naturally with `whisker` / `Layer` contexts! (In `alpha`, any `d` in white can be erased to `Id(white)`, so `d @ e` erases `e` via `Erase(e).whisker(left=d)`; in `beta`, erasing a closed/scalar subgraph works identically via whiskering, and erasing an arbitrary relation `R: X -> Y` goes to the full relation `T(X, Y) = discard(X) >> start(Y)` so `R & S -> R & T = R`!)
>      - **`Insert(diagram)`** (black / odd region only, directed `M(dom) <= M(cod)`): the exact cut-dual of `Erase`! In a black region, `M(d)` is conjugated by `~`, so `Id(black)` (bottom in white) entails any `d` in black (wait: check the polarity carefully! Inside ONE cut, `~(~d)` vs `~top`: in `alpha.Model`, `M(Id(black))` is `False` (empty black sheet = `~True = False`, wait: check `alpha.Model` carefully!). Verify the exact sign of `M(d)` inside `alpha.Model` and `beta.Model` so that **every** rewrite step `r: dom -> cod` satisfies `M(dom) <= M(cod)` in white regions, and wrapping a rewrite inside a `Cut` reverses entailment (`r: dom -> cod` in black gives `~r: ~cod -> ~dom` in white)!).
>      - **`Iterate(diagram, target, *, is_dagger=False)`** (and `Deiterate` or `Iterate(..., is_dagger=True)`): copying a graph `d` into an adjacent cut (or deeper cut): e.g. `d @ ~e -> d @ ~(d.negative() @ e)` in `alpha` (and in `beta`, `d & ~e -> d & ~(d.negative() & e)` / handling shared lines of identity cleanly!). Reversible (`M(dom) == M(cod)` in every model).
> 2. **Deep inference (rewriting inside `Cut`s) & animation (`to_gif`)**:
>    - Check how `rewrite.Layer` handles a hole inside a `Cut` (i.e. inside `Box.args`):
>      - `Layer.fill` uses `Functor`, which recurses into `Box.args`, so `dom` and `cod` substitute holes inside `Cut`!
>      - Check `Layer.steps` (`self.context.boxes` does NOT recurse into `Box.args` — fix or support nested holes cleanly if needed, without breaking existing `rewrite.py` tests!).
>      - Check `Layer.frame(t)` for `to_gif()`: `monoidal.Functor(..., cod=Drawing)` calls `other.to_drawing()` on bubbles instead of recursing into `other.args`, so a hole inside a `Cut` needs `Cut`/bubble drawing to substitute `step.frame(t)` so animated GIFs play steps inside cuts!
>      - Provide a clean helper like `Rewrite.cut()` (or `~rewrite` if sensible — check polarity: if `r: d -> e` is valid in white `M(d) <= M(e)`, then in black `r.negative()` has reversed entailment, and `~r` in white goes `~e -> ~d`!). Keep the polarity convention crystal-clear and tested against `alpha.Model` and `beta.Model`!
> 3. **Double-cut elimination & `Formula.to_diagram()`**:
>    - Add a method (e.g. `Diagram.eliminate_double_cuts()` or `Diagram.double_cut_rewrite()`) that returns a `Rewrite` eliminating all nested double cuts `~~d -> d` down to a simplified diagram.
>    - Check `Formula.to_diagram()`: currently `Forall(X)(lambda x: P(x) <= Q(x)).to_diagram()` produces 4 nested cuts (`~Exists(~(~(P & ~Q)))`, visible in `docs/_static/peirce/forall.svg`) instead of the clean 2-cut scroll (`~Exists(P & ~Q)`). Simplify trivial double cuts `~~d` during `Formula.to_diagram()` (or via `Diagram.simplify()`) ONLY if it stays pure, clean, and preserves `formula.eval(M) == M(diagram) == diagram.to_formula().eval(M)` — and if `docs/_static/peirce/forall.svg` changes, regenerate and visually inspect it with `view_media`!
> 4. **Showcase proof & animated GIF**:
>    - Prove **modus ponens** `p & (p <= q) -> q` (i.e. `p @ ~(p @ ~q) -> q`) as a composed `alpha.Rewrite` (deiterate `p`, eliminate double cut `~~q -> q`, erase `p`), assert soundness `M(step.dom) <= M(step.cod)` on every truth assignment, and render it as a doctest GIF (e.g. `docs/_static/peirce/modus-ponens.gif`) inspected visually with `view_media`!
>    - Also show a `beta` proof (e.g. universal instantiation or syllogism `∀x.(P(x) → Q(x)) ∧ P(a) → Q(a)` or double-cut elimination on `Forall(X)(lambda x: P(x) <= Q(x))`) verified on `beta.Model`s!
>
> ### Quality & delivery
>
> - Follow `STYLE.md`, `CONTRIBUTING.md`, and `RULES.md` (start with `TODO.md`, checkbox mutex, delete `TODO.md` when done).
> - Add unit tests in `test/peirce/alpha.py` and `test/peirce/beta.py` (checking soundness `M(r.dom) <= M(r.cod)` exhaustively across models, invertibility of `DoubleCut` and `Iterate`, deep inference inside cuts, and `to_gif` frame rendering).
> - Add doctests (satisfying the `doctest` CI gate) and a `changelog.d/` fragment.
> - Update `docs/api/peirce.rst` if any new public classes need listing in autosummary.
> - Run `next-checks` (including `pflake8`, `ruff`, `ty`, `vulture`, tests, doctests), visually inspect any new/updated SVG or GIF with `view_media`, wait for green CI and cubic approval, and merge into `main`.
>
> Do the work yourself and do not create another thread. When merged (or if blocked), use `send_thread_message` to report the PR URL, merge commit SHA, summary of classes/rules added, and verification results (with any rendered GIF/SVG paths via `media_paths`) to `T-2dac708e-9f80-4af8-8397-d5611c475d2e`.

- [x] alpha.Rewrite, beta.Rewrite and the steps DoubleCut, Erase, Insert, Iterate with their polarity checked on alpha.Model and beta.Model
- [x] Deep inference: Layer.steps and Layer.frame reach holes inside a Cut, and Rewrite.cut puts a rewrite inside a cut with entailment reversed
- [x] Double-cut elimination as a Rewrite, and Formula.to_diagram without trivial double cuts (forall.svg regenerated and inspected)
- [x] Modus ponens as an alpha rewrite with its gif, and a beta proof checked on models
- [WIP] @T-8932a954-2026-12-04 18:23 Tests in test/peirce, doctests, changelog fragment, docs/api
- [ ] next-checks green, PR open, CI and cubic green, merged into main, reported to T-2dac708e
