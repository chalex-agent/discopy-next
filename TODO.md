> DisCoPy issue triage: fix every open bug that needs no design decision from me (toumix).
>
> Follow toumix/desire's AGENTS.md (Daylight) with toumix/memory's config, board and WORK/ notes. The test for "no design decision" is OPERATIONS.md § "Bugs in a next repo": what is right is already said by a law, a docstring, STYLE.md or upstream behaviour, and the fix picks nothing (no new public name beyond the protocol it completes, no convention changed, no choice between readings the issue leaves open). Leave alone any bug an open PR already addresses, any issue carrying an unanswered ask from either installation (ours or daydream6728/nightmare6728's), and anything the board ties to a pending decision or to someone else's in-flight work (e.g. #763/#838 factories and levels, #700, #410/#666/#747/#804 behind the #773 ADR, the style series).
>
> Scope: open bug issues on rel-int/discopy-next (375 open issues, many are not bugs). Also read the open bug issues on upstream discopy/discopy (e.g. #833 stream.Ty ** 0, #621, #534, #535, #596, #216, #236, #274): reproduce each on next `main` and, if still broken there and decision-free, fix it in next only (no upstream PRs). Start with #882 (TODO guard failing at startup on every PR) if it is not already fixed, since it blocks every PR's checks.
>
> One focused PR per bug (or per tight cluster), closing its issue, with a regression test; merge per the repo's rules once green. Write the WORK/ notes and the day PR comment as the rules say. Do the work yourself; do not create other threads. Don't ask me design questions in batches: for bugs that turn out to need a decision, list them with the one question each needs.
>
> When done, reply to this Puck thread with: what you fixed (PR links), what you skipped and why in one line each, and the decisions needed.

- [WIP] @T-5beb02ee-2026-12-03 10:05 optyx.core.diagram.Box.dagger flips is_dagger on a box with no array, as cat.Box.dagger does, closing #811, with a regression test
- [WIP] @T-5beb02ee-2026-12-03 10:05 Undeclare the dagger laws of optyx.core and optyx.channel that hold once a free box has a dagger, checked on the property matrix
