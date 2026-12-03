> 2. you’re right a layer should have non intersecting locations
> 4. jump to fixing

- [x] Enforce non-intersecting `locations` in `Layer`, `Layer.tensor`, `Layer.merge`, `foliation()`, and `Hypergraph.to_diagram()`, and update `docs/adr/2026-12-03-boxes-have-locations.md`
- [x] Propagate inner `locations` through compound boxes (`Bubble`/`Box.args`, `Trace`, `Feedback`, `Curry`, `Sum`, `Bang`, `Controlled`)
- [x] Make `Diagram.place()` / `normal_form()` confluent with planar tie-breaking and canonical box key
- [x] Wire `locations` into `CMap.match` / `complement` / `sweep`
- [x] Make `to_term()`, `Application.canonical_form()`, `Let.canonical_form()`, and `Let.normal_form()` respect `locations`
- [x] Add changelog fragment in `changelog.d/`, run tests + linters + post-check, delete `TODO.md`
