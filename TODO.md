> Split the total order (`order_key`, `compare`, `<`, `<=`, `>`, `>=`) out of `discopy.testable.Serialisable` into a separate `Sortable` ABC/mixin in `rel-int/discopy-next`, and also fix the 1-line mixed-levels bug in `closed.markov.Diagram.box_to_term`.
>
> 1. **Split `Sortable` from `Serialisable` (`discopy/testable.py` and subclasses):**
>    - Motivation: `discopy.peirce` is getting a `Formula(closed.markov.TermBase)` class where `<=` and `>=` are logical implication (`Implies`). Right now `Serialisable` defines `<`, `<=`, `>`, `>=` on every serialisable class. Splitting `Sortable` out lets classes be `Serialisable` (serialisation, `to_tree`/`from_tree`, `repr_transparency`, `str_transparency`, `pickling`, `copying`) without being forced into the syntactic total order (`<`, `<=`, `>`, `>=`).
>    - Keep `Sortable` inherited by the classes that currently rely on `<`/`<=`/`>`/`>=` (`cat.Ob`, `cat.Arrow`, `cat.TermBase`, `closed.monoidal.TermBase`, `frobenius.TermBase`, etc. — check all `Serialisable` subclasses and tests such as `test/testable.py` so existing ordering behavior stays intact, while making it clean for a subclass like `peirce` `Formula` or `Array` to be `Serialisable` without `Sortable` or to override `<=`/`>=` cleanly).
>    - Check `attribute_key` and `order_key`: keep `Sortable` clean, minimal, documented with numpydoc and doctests (`doctest_coverage.py`).
>
> 2. **Fix `closed.markov.Diagram.box_to_term` (`discopy/closed/markov.py`):**
>    - Currently `box_to_term` calls bare `Tuple(*args)` instead of `cls.ob.Tuple(*args)` (or `self.ob.Tuple`), which raises `TypeError: Expected a type of closed.markov.Ty, got one of lambek.abstract.Ty instead` when calling `abstract.Diagram.from_categorial(d).to_term()` on a categorial parse tree (e.g. from Bobcat). Fix this and add a regression test in `test/lambek/abstract.py` (or `test/closed/markov.py`) converting a categorial parse tree ("Alice loves a mortal") through `abstract.Diagram.from_categorial(d).to_term()`.
>
> Follow `RULES.md` (start with `TODO.md`, commit and push to a branch, open a PR, delete `TODO.md` when done, add a `changelog.d/` fragment, run checks from `CONTRIBUTING.md`, handle CI and cubic review, and merge when green and approved).

- [x] Split Sortable (order_key, compare, <, <=, >, >=) out of Serialisable, inherited by every class that is ordered today
- [x] Fix closed.markov.Diagram.box_to_term building terms at closed.markov rather than the caller's level, with a regression test on Alice loves a mortal
- [ ] Changelog fragments, run the checks of CONTRIBUTING.md
- [x] File the pre-existing to_term round trip failure on a tuple, filed as #955
