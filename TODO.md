have a look at the current attempt to devise a new search strategy for discopy-next's property testing suite based on boltzmann sampling. each tuning round takes hours. i think we are overkilling it. what could be a simpler way to test discopy and sample diagrams? grill me on this new design. just focus on the property testing part of it, drop the synthetic data goal and avoid any expensive tuning (we can have some if cheap with few parameters, no need to have a prior over everything). we want to avoid rejection sampling.
please reorganize the content/joseph/boltzmann directory such that the method that will ultimately be used for property testing is clearly separated from the one meant for generating synthetic data. both should be based on the boltzmann library, but the generated species need not to be the same. analyze the needs for discopy's property testing and investigate from scratch a new way to sample diagrams in such a way that we can have trust in the property testing suite, and avoid timeouts on github CI. make a new branch on top of wiki:claude/boltzmann-per-axiom (call it claude/boltzmann-proptest), and also a new branch off discopy-next:claude/boltzmann-types, rebased on discopy-next:amp/generators.

- [x] Rebase claude/boltzmann-types onto amp/generators, squashed: its commits conflict one by one with the slots, their net diff only in `CHANGELOG.md`
- [x] Measure discopy's own strategies on the `pr` budget as the baseline: the skeletons of rel-int/wiki `content/joseph/proptest/` are compared against it there
- [ ] Decide with the human, after the design review on the wiki page, whether the skeleton sampler moves into `discopy.testable` (it needs only the `Provider` hook and `generator_strategy(dom, cod)`), and whether `abc` alphabets are still needed
- [ ] File: `CMap[compact.Diagram].cmap_roundtrip` fails on `CMap.from_box(Box('f', a, a, z=1))`: a box with a winding decodes to `f.r`, which reads back as the rotation of `f`, another map
- [ ] File: `Matrix[int].str_transparency` fails above 1,000 entries, whose string numpy elides
- [ ] Discuss: no sampler of derivations draws `!L*` in `bang.Diagram` or a curry box in `Hypergraph[closed.Diagram]` and `Hypergraph[lambek.abstract.Diagram]`, so their 8 broken dagger laws are never caught: declare these boxes as rules or generators
- [ ] Design review answered "yes to all": trust is "find once, replay forever", the example database with the nightly `explore` budget discovering what `pr` misses
- [ ] Per-class rule weights (never per law), e.g. to lift copies and merges in `map_agreement`
- [ ] Keep coercing a conclusion that misses its goal with a generator on each side
- [ ] Draw the wirings as a second species instead of discopy's `quotient_strategy`
- [ ] Draw the base terms of the 41 constructions (lens, para, op, Kleisli, ...) from skeletons
- [ ] Move the skeleton sampler into `discopy.testable`, needing only the `Provider` hook and `generator_strategy(dom, cod)`, with its closed form and no dependency on the wiki's `boltzmann`
- [ ] Cap the size of drawn objects, e.g. the dimensions of a `Matrix`
