> Every functor class declares the abc its codomain must subclass, and the constructor raises when it does not (toumix, approving the inventory: "we already decided to move the stream primitives to a new subpackage discopy.dataflow, otherwise all your propostions make sense"; then, for Array, Tensor and Channel while Hypergraph and CMap are figured out in their own thread: "yes let's go").

- [x] matrix.Array: the array plumbing, sums and delay, declaring no category; Matrix and Tensor are siblings on it
- [x] Tensor declares HypergraphCategory and DaggerMonoidalCategory, with its own braid, merge and basis
- [x] quantum.Channel on Array, dagger compact with copy and discard on classical wires, to_tensor an explicit doubling functor
- [x] peirce.alpha tests for Array rather than Matrix
- [x] requires on every functor class, checked at construction, call-time fallbacks deleted, filed as #932
- [x] Hypergraph and CMap, after the design thread T-d55d90a2 reports, filed as #783
- [x] merge amp/dataflow once it is pushed
- [WIP] @T-dd7f30d1-2026-12-03 18:14 changelog, ADR, checks
