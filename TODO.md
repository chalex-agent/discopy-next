> toumix, live (2026-11-30), answering Antigravity's ask on discopy-next#743 (https://github.com/rel-int/discopy-next/pull/743#issuecomment-7215450019): "yes it should".
>
> The ask: `compact` re-exports `pivotal.Ty`, so `isinstance(compact.Diagram.id(), closed.symmetric.Diagram)` is True while `isinstance(compact.Ty('x'), closed.symmetric.Ty)` is False; the same holds for `frobenius.Ty` vs `closed.markov.Ty` (since #744). Its default, now ruled: give `compact` a `Ty` subclassing `closed.symmetric.Ty`, and `frobenius` one subclassing `closed.markov.Ty`.
>
> Do it on a new branch from rel-int/discopy-next `main` (which now has #737, #743, #744 and #781), with a regression test for both isinstance checks and a changelog fragment in `changelog.d/`. Open a dedicated PR and get its checks green.
>
> Collision: #679 (a Ty in each module, ours, conflicting with main) also defines `compact.Ty(ribbon.Ty, symmetric.Ty)` and `frobenius.Ty`. Don't touch #679; say in your PR how the two meet, and note it on #679's WORK note.
>
> Follow toumix/desire's AGENTS.md and OPERATIONS.md (merging: an agent merges our PR on the next repo once main's required checks and an approving review pass with no open threads). Write the WORK notes in toumix/memory and comment on the day PR. Do the work yourself, no child threads. Reply to this thread when it's merged or blocked.

- [WIP] @T-ff6d88dc-2026-11-30 09:26 `compact.Ty` a `closed.symmetric.Ty`, `frobenius.Ty` a `closed.markov.Ty`
- [WIP] @T-ff6d88dc-2026-11-30 09:26 regression test for both isinstance checks
- [WIP] @T-ff6d88dc-2026-11-30 09:26 changelog fragment
- [WIP] @T-ff6d88dc-2026-11-30 09:37 say in the PR how it meets #679
