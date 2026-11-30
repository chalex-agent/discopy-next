> In rel-int/discopy-next (origin/main), add `discopy.optyx` and `discopy.quantum` to the property matrix in `proptest/`, so their categories are checked against the laws of `discopy.abc` like the rest of the package. Read `discopy/testable.py` first: it explains how a category enrols (`Testable`, strategies, `Axiom`, declaring laws failing or inapplicable).
>
> Why: toumix wants to know whether unit tests can eventually be retired in favour of doctests plus property tests. A coverage measurement on main at abbcb7e (without slow tests) gave 83.8% of `discopy/` from doctests alone, 46.1% from the matrix under the `pr` profile, 86.4% combined, and 97.5% for the full PR suite. Of the 4,003 lines only the unit tests reach, optyx accounts for 1,354 (the matrix covers 0% of optyx) and quantum for 760 (the matrix covers 32% of it). Report the line coverage of optyx/ and quantum/ from `proptest/` before and after your change.
>
> Follow the repo's AGENTS.md, RULES.md and CONTRIBUTING.md (TODO.md with this prompt verbatim, changelog fragment, checks). A law that fails on a counterexample is filed as an issue and declared failing rather than worked around. Note: `coverage run` over `proptest/ -n auto` can lose the xdist worker's data (#799); measure without `-n auto` if that happens. Do the work yourself; don't create another thread.

- [WIP] @T-69108ce4-2026-11-30 12:38 Measure the line coverage of optyx/ and quantum/ from proptest/ on main
- [WIP] @T-69108ce4-2026-11-30 12:38 Enrol quantum circuits in the matrix with a strategy over their gates
- [WIP] @T-69108ce4-2026-11-30 12:39 Enrol ZX diagrams and quantum channels
- [WIP] @T-69108ce4-2026-11-30 12:39 Enrol the optyx diagrams
- [WIP] @T-69108ce4-2026-11-30 12:39 File and declare failing each law a counterexample breaks
- [ ] Measure the coverage after, report it on the PR
- [ ] Changelog fragment, docs, checks
