> for now, aside from ABC and rewriting, only premonoidal diagrams are formalised in lean, start a thread to formalize all the other free diagrams (starting small, let's say with monoidal). discolean's file and type structure should match that of discopy. the diagram implementations themselves should be completely constructive (no prop, no quotient, only subtypes and results about normalization), loosely matching the python code (abstracting away idiosyncracies and QoL features) while keeping its theoretical essence. suggest a good revised scaffolding of discolean, and start working on the encoding of monoidal diagrams, and comparison up to interchange.

- [x] Propose a revised scaffolding of discolean mirroring discopy's modules and types, and agree it before moving any file
- [x] Diagram.interchange of two adjacent layers, as monoidal.Diagram.interchange, with its inverse and the relation it generates
- [x] Interchange is a congruence and the interchange law holds up to it for any two diagrams
- [ ] The orbit of a diagram under interchangers, as InterchangeEquation.orbit, complete and decidable
- [ ] A normal form: equal normal forms if and only if equal up to interchange
- [ ] Restate the main theorems in Statements, audit them, document in the README, add a changelog fragment
- [WIP] @T-6b0a3467-9d63-4232-bd30-9d5b9dd4ae67-2026-12-04 13:43 Merge latest origin/main and adapt the DisCoLean architecture to the factory refactor, preserving the pushed prototype
- [x] scaffold the hierarchy for diagrams up to symmetric
- [WIP] @T-6b0a3467-9d63-4232-bd30-9d5b9dd4ae67-2026-12-04 17:04 Implement this contract through symmetric, and figure out a way to account for 2-categories and coloured regions. it should make use of the same idea that discopy uses, where object structure is categorified by default (over a single object for 1-categories) which can be used to represent coloured wires for 2-categories
