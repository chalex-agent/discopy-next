> cubic-dev-ai's review of 98367cc8f on #990 (https://github.com/rel-int/discopy-next/pull/990#pullrequestreview-6232445979):
>
> 1. discopy/optyx/core/zx.py:322 [P1] `str(Z(1, 1))` and `str(X(1, 1))` now raise `AttributeError` because ordinary `diagram.Ob` atoms have no `time_step`; read the attribute with a zero default before adding the delay suffix.
> 2. discopy/optyx/photonic.py:773 [P2] These custom reconstructions discard the box delay: `BBS(...).delay().dagger()` and `.conjugate()` reset `time_step` to zero instead of preserving the delayed wire semantics. Rebuild through `self.rebuild(is_dagger=not self.is_dagger)` and `self.rebuild(is_conj=not self.is_conj)` so delayed beam splitters remain delayed.
> 3. discopy/optyx/core/zw.py:338 [P2] `ZBox` now supports different leg types, but `is_close` still ignores `typ`, so delayed and undelayed boxes with identical amplitudes compare close despite having different boundaries. Include `self.typ != other.typ` in the boundary check.
> 4. changelog.d/amp-box-fields.fixed.md:7 [P3] The changelog reference is inconsistent: it displays `next#990` but links to pull request `#986`.

- [WIP] @T-46f06bdd-6769-4e2c-9f4b-de44d781f62d-2026-12-08 01:16 1: measured false: diagram.Ob has a time_step and str(Z(1, 1)) is 'Z(1, 1)'; reply with the evidence
- [WIP] @T-46f06bdd-6769-4e2c-9f4b-de44d781f62d-2026-12-08 01:09 2: BBS dagger and conjugate rebuild, so a delayed beam splitter stays delayed
- [WIP] @T-46f06bdd-6769-4e2c-9f4b-de44d781f62d-2026-12-08 01:09 3: ZBox.is_close compares the type of the legs
- [WIP] @T-46f06bdd-6769-4e2c-9f4b-de44d781f62d-2026-12-08 01:10 4: the changelog links #990
- [WIP] @T-46f06bdd-6769-4e2c-9f4b-de44d781f62d-2026-12-08 01:14 5: measured false: the optyx diagram delays, Feedback.delay's doctest and test pass; reply with the evidence
- [WIP] @T-46f06bdd-6769-4e2c-9f4b-de44d781f62d-2026-12-08 01:14 6: ZBox.dagger and conjugate build type(self)
- [WIP] @T-46f06bdd-6769-4e2c-9f4b-de44d781f62d-2026-12-08 01:14 7: the changelog says how Measure and Encode delay apart from the maps
- [WIP] @T-46f06bdd-6769-4e2c-9f4b-de44d781f62d-2026-12-08 01:14 8: CQMap.rebuild reads a delay step only from an integer time step
