> toumix ruled on 2026-12-03 (relayed on #813): "make cups and spiders structural, with the type naming its Frobenius structure", not modulo evaluation.
>
> The 🌙 Evening run of 2026-12-09 (https://ampcode.com/threads/T-7d5070cb-6d3a-4dd4-8012-2455dc2de46f) gave this session:
>
> > Build rel-int/discopy-next#813 on a new branch from current `main` (`78fac75b`, with #990 and #783 merged). USER ruled on 12-03 (relayed on the issue): make cups and spiders structural in `optyx.core.diagram`, with the type naming its Frobenius structure, not modulo evaluation. The circuit half was built by #987 (merged 12-08, ADR `2026-12-08-circuits-have-structural-spiders.md`): follow it. About twenty laws of `optyx.core.diagram.Diagram` are declared failing on #813; lift those it fixes. Also look at #989 (comparing the rotation of a composite of free optyx core boxes recurses without end in `Hypergraph.from_box`): fix it in the same pull request if it sits in the same code, else leave it and say so.

- [WIP] @T-01a25863-2026-12-09 01:26 Make the spiders of optyx.core diagrams structural: the hypergraph a core diagram compares up to fuses a Spider with no phase, the Frobenius structure its type names
- [WIP] @T-01a25863-2026-12-09 01:26 Fix #989: comparing the rotation of a composite of core boxes recursed in Hypergraph.from_box
- [WIP] @T-01a25863-2026-12-09 01:26 Lift the declarations of #813 and #989 the change fixes, run the matrix on optyx.core.diagram
- [ ] Tests, doctests, ADR, changelog fragments
- [ ] Run the optyx tests and the doctests of optyx
