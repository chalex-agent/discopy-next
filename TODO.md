> cubic-dev-ai, review of 2de0faff0:
> 1. P2: The intermediate loop only checks that `slide` does not raise; it never validates the returned drawing.
> 2. P2: The new `set(edge) <= wired` clause also accepts boundary-to-boundary wires through any moving crossing, even one that touches no box. Restrict the acceptance so the wire must pass through a crossing adjacent to the touched box.

- [ ] 1: assert the crossings shrink into the box at t = .5
- [ ] 2: accept only the wires of the group of moving crossings next to the box, and test an unrelated crossing still raises
