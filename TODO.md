> 1. Ok
> 2. Over and Under in the annotation edsl should call to .over and .under by name, not by operator, as to avoid this in the future
> 3. Add a new .extensionally method to Axiom, which would be sort of like .up_to but would sample function argument via a hypothesis strategy.
> 4. Yes, mark fixpoints axioms as failing, we should avoid being stuck into infinite loops as much as possible, mark such cells as failing

- [WIP] @T-751f3d98-2026-12-08 17:43 enrol `python.multiplicative.Function` in the property matrix with a `strategy` of tabled functions
- [WIP] @T-751f3d98-2026-12-08 17:43 `testable.Over` and `Under` call `.over` and `.under` by name
- [WIP] @T-751f3d98-2026-12-08 17:43 `Axiom.extensionally`: compare by graphs, drawing function arguments from the category's strategy; the currying laws of `python.multiplicative` use it
- [WIP] @T-751f3d98-2026-12-08 17:43 `fix` raises `Divergence` on a cycle, as on `amp/python-rig`, and the fixed-point laws of `python.multiplicative` are declared failing (#1001)
- [ ] changelog fragments, next-checks and the matrix cells of `python.multiplicative` and of every closed category
