> Rename `discopy.peirce.formula.Syntax` to `discopy.peirce.formula.Diagram` (with no deprecation alias) in `rel-int/discopy-next`.
>
> Check all references in `discopy/`, `test/`, `docs/`, `changelog.d/` (don't touch already-merged changelog fragments unless appropriate; add a `changelog.d/` fragment for the rename). Also check `test/cat.py` and `test/api_names.py` and `proptest -k peirce` to ensure everything passes cleanly.

- [WIP] @T-5fdc35b2-2026-12-04 15:13 Rename `formula.Syntax` to `formula.Diagram`, annotations needing `alpha.Diagram` spelled out
- [WIP] @T-5fdc35b2-2026-12-04 15:13 Check references in discopy/, test/, docs/, changelog.d/ and add a fragment
- [WIP] @T-5fdc35b2-2026-12-04 15:13 Run CONTRIBUTING checks, test/cat.py, test/api_names.py, proptest -k peirce
