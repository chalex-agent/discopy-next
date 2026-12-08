> **cubic-dev-ai[bot]** on test/balanced.py:105: [P2] This regression test covers only `markov` and `feedback.markov`, while the PR cites `frobenius` and about twenty other levels as broken by #993. Add the other affected levels to the loop, or a parametrised check over the levels that build a `DualRail`, so the fix is pinned where the bug was reported.
>
> **cubic-dev-ai[bot]** on discopy/testable.py:1603: [P2] `Factory.build` passes level-specific roots after the factory root, but this flattened reverse traversal lets the factory root overwrite their shadowing attributes. Resolve each attribute using the effective MRO precedence before rebinding it.

- [WIP] @T-01a25126-3329-7795-8453-9309e8fa335b-2026-12-08 09:03 test/balanced.py:105 cover every level #993 broke
- [WIP] @T-01a25126-3329-7795-8453-9309e8fa335b-2026-12-08 09:01 discopy/testable.py:1603 resolve inherited attributes in MRO precedence
