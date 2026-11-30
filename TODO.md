Reproduce Dudzik & Veličković, *Graph Neural Networks are Dynamic Programmers* (arXiv:2203.15544), on `discopy.neural` (rel-int/discopy-next, next `main`). This is row 3/4 of the batch in wiki#244 (`content/alexis/cdl_repro.md`); read the row first. CPU only, capped at $5. Do the work yourself and do not create other threads.

Plan:
1. Add edge-centric messages to the recursion stack: a factor per edge or triplet in `wiring.routing`, plus a semiring-generic reply.
2. Run V2 vs V3 with PGN, Table 2's setup, on the CLRS tasks shared with `clrs_baseline` (wiki#184) as listed on the page. Compare against the paper's Table 2 OOD numbers and against `clrs_baseline` at matched data.

Constraints:
- Do not sample the wiki's held-out CLRS tasks (dijkstra, floyd_warshall, matrix_chain_order, optimal_bst, and the other graph tasks). Running them is Alexis's call.
- Runs are not bit-reproducible, so give verdicts over 3 seeds.

Library work goes to rel-int/discopy-next as PRs. Experiments and the page go in the wiki under `content/alexis/cdl_repro/`.

- [x] `wiring.Span`, `edges`, `triplets`: polynomial spans on the powers of the nodes
- [x] `propagation.Semiring` (`REAL`, `LOG`, `MAX_PLUS`, `MIN_PLUS`) and `transform`, the integral transform
- [x] `propagation.reply(..., semiring=...)`
- [ ] the experiment on the wiki, linking back here
