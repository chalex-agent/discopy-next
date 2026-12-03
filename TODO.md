> 4. jump to fixing

- [ ] Fix `attribute_key` on `frozenset`/`set`/`dict` and lazy `repr` tie-breaker in `Serialisable.compare` (`discopy/testable.py`)
- [ ] Fix `Hypergraph.box_setoid` to build on `box.setoid()`, handle diagram-valued fields cleanly, and use it in `extend_box` and `Rewriter.matches` (`discopy/hypergraph.py`)
- [ ] Fix `utils.Node.__hash__` to preserve `a == b => hash(a) == hash(b)` (`discopy/utils.py`)
- [ ] Add changelog fragment, run tests and linters, delete `TODO.md`
