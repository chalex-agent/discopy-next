> have a look at discopy-next's main branch, and investigate potential new usage of the factory refactor. hunt for small classes that only contain classvar bindings or late-bindings on classes, and find a way to save more lines. it could be using the factories as is, or mandate some restructuring first to take advantage of it.
>
> File the bug and open a PR with the prototype, then start on TermBase

- [WIP] @T-01a25126-3329-7795-8453-9309e8fa335b-2026-12-08 08:53 Bind the inherited level attributes of a hand-written factory class to its level, as a built class gets, and delete the 27 lines that restated them
- [x] Fix to_braided at every level whose DualRail is built (#993), with a regression test
- [ ] Add changelog fragments
