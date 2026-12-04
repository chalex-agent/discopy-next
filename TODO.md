> Move `peirce` out of `docs/api/semantics.rst` to its own top-level API section `docs/api/peirce.rst`, and add doctest diagrams to `discopy/peirce/` showing the back-and-forth from `Formula` to `Diagram` and back.
>
> 1. **Move `peirce` to its own Reference API page:**
>    - Remove `peirce` from `docs/api/semantics.rst`.
>    - Create `docs/api/peirce.rst` (following the exact pattern of `docs/api/lambek.rst` and `docs/api/quantum.rst`: `.. automodule:: discopy.peirce` and `.. autosummary::` listing `alpha`, `beta`, `formula`).
>    - Add `api/peirce` to the `Reference API` toctree in `docs/index.rst` (beside `api/lambek`, `api/neural`, `api/optyx`, `api/quantum`).
>    - Check `test/api_names.py` and Sphinx docs build to make sure all references and autosummary entries are clean.
>
> 2. **Add `Formula <-> Diagram` doctest diagrams in `discopy/peirce/`:**
>    - Add concise, illustrative doctest examples with `draw(doctest="docs/_static/peirce/<name>.svg")` and `.. image:: /_static/peirce/<name>.svg` (`:align: center`) in `discopy/peirce/` (`__init__.py`, `alpha.py`, `beta.py`, `formula.py`) that clearly show the back-and-forth between `Formula` and `Diagram` (`to_diagram()` and `to_formula()` / `Formula.from_diagram()`):
>      - **Alpha (propositional):** e.g. implication `p <= q` compiled to `~(p & ~q)` (nested white/black cuts) and read back with `.to_formula()`.
>      - **Beta (first-order):** e.g. `Exists(X)(lambda x: P(x) & ~Q(x))` and/or `Forall(X)(lambda x: P(x) <= Q(x))` (or `Exists(X)(lambda x: mortal(x) & loves(x, Thetis))` / an `Equation` or diagram showing white lines of identity + black cuts), compiled via `.to_diagram()` and read back via `.to_formula()`, verifying semantic equivalence in `Model`.
>      - **Higher-order (`formula.py`):** e.g. `Forall(X >> Prop)(lambda P: Exists(X)(lambda x: P(x)))` compiled via `.to_diagram()` (showing the powerset wire `(X >> Prop)` and `In` box) and read back via `.to_formula()`.
>    - Visually inspect every generated SVG (convert to PNG with `magick` or view directly with `view_media`) to confirm the labels, cuts, colours, and layout are clean and readable, and commit the baseline SVGs under `docs/_static/peirce/`.
>
> Note: PR #966 (renaming `peirce.formula.Syntax` -> `peirce.formula.Diagram`) is currently merging into `main`; check `origin/main` and merge it in if needed before finalizing so there are no stale `Syntax` references.
>
> Follow `RULES.md` (start with `TODO.md`, commit and push to a branch, open a PR, delete `TODO.md` when done, add a `changelog.d/` fragment if needed or `no-changelog` if docs-only — note docstring edits in `discopy/` trigger the `changelog` check so add a fragment or check CI, run checks from `CONTRIBUTING.md`, handle CI and cubic review, and merge when green and approved).

- [x] docs/api/peirce.rst as its own Reference API page, out of semantics.rst, in index.rst's toctree
- [x] Drawing: a wire or spider inside one dark region is drawn in the colour readable over it, so that lines of identity show in a black region
- [x] Doctest diagrams of Formula -> Diagram -> Formula: alpha (p <= q), beta (first order), formula (higher order), each SVG inspected
- [x] changelog.d fragment, CONTRIBUTING checks, api_names, Sphinx build
- [x] Merge origin/main with #966 (Syntax -> Diagram) once it lands
- [WIP] @T-cc87cb0d-2026-12-04 16:08 PR, CI, cubic review, merge
