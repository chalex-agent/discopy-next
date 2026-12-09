> i'd like to repurpose this session to investigate CI matters specifically on discopy-next, can you look into this issue? https://github.com/rel-int/discopy-next/issues/1013
>
> can you just decrease the test_pure_random full sizes a bit instead if just deleting them?

- [x] Shrink the full tail of test_pure_random from (24, 25) to (24, )
- [x] Raise the benchmark job's timeout to 45 min and correct its comment
- [WIP] @T-02ff314f-2438-4b92-b976-f26b0173490c-2026-12-09 13:33 Add a changelog.d project fragment
