> some time ago, on the original property testing PR (discopy-next#1), i implemented the feature of auto-generating box subclasses so that we no longer had to do the whole class Swap(symmetric.Swap): ... and Diagram.swap_factory = Swap gymnastic, but instead invert control by automatically generating Diagram.Swap and optionally add a shortcut to each module as Swap = Diagram.Swap. We already have @rules, which describe the internal logic of each category as inference rules. In this refactor that never landed (which you can consult at commit ef86d2e9435c0705d9febc51cb8e5a30dc14034a), I added a special kind of rule for axioms (in the inference rule sense, a @rule with no hom premisse, not an @axiom), which I called Generator, which replaced factories altogether by dynamically creating (and caching) subclasses of each Box from one level of the hierarchy to another, using the systematic inheritance pattern. I ended up removing it from the property testing PR to simplify it, but we're considering re-introducing it on the latest discopy-next.
> Analyse the linked commit and the current state of discopy-next and report to me how to best re-integrate that global refactor and make the most out of it. The ultimate goal is to do away with all `*_factory`s of discopy and ease the definition of new diagram classes such a way that code grows linearly instead of quadratically in the number of generators.
>
> [after a grilling session whose settled design is https://ampcode.com/artifacts/re-integrating-generator-from-factory-to-declared-generators-273913b5-b368-46f6-8672-a7ba93fcb3c6]
>
> yes, get to work, machine. let's drop the max 1000 LOC diff constraint on this PR and do everything on the same one. after implementing the necessary infrastructure, the global refactor itself will be mechanical and hopefully delete a bunch of LOCs too.

- [x] Mechanism: split Declaration (classmethod moves to Rule and Axiom), add Slot with per-level building, .extend mixins, lazy module exports, subscripts carrying their slots, the *_factory deprecation shim and the tests of ef86d2e9 (is_generator/generator stay, as atoms() already means the generators a term names)
- [x] cat and monoidal on slots, equation_factory becomes Equation
- [x] The symmetric spine on slots: braided, balanced, traced, symmetric, markov, comarkov, spacial
- [ ] Dualities on slots: rigid, pivotal, ribbon, compact, frobenius, tensor (dtype fix), hypergraph, cmap
- [x] Exponentials and time on slots: biclosed, closed, feedback, stream, bang, interaction
- [x] Terms on slots, on Ty and TermBase
- [x] Applications on slots: lambek, quantum, optyx, neural, peirce, egraph and the rest
- [WIP] @T-6271be71-c7d7-4ae7-bf06-85bc2b06ce22-2026-11-26 17:01 Generator(Slot, Rule): rule and premises on root classes, one functor dispatch through box.rule, Rule.admissible
- [ ] Plumbing as an admissible rule; structural_boxes read from declarations, the boundary law replacing assert_structural_boxes
- [ ] Regenerate DisCoLean/ABC.lean if needed, remove the shim, docs and changelog
- [x] Remove the redundant late bindings (Functor rebindings, Ty term classes as slots) and rewrite README, notebook, doctest and test examples off the legacy override pattern
- [x] Kappa terms on slots: Variable/Constant/Application/Kappa/Sampler slots of TermBase, which a level still opts into with kappa_calculus (now returning the TermBase alone)
- [x] Rebuild and serialisation from serialised_attrs: constructor arguments apart from state (is_dagger, dom/cod, time_step, z) set after construction; default __getnewargs__/to_tree/from_tree/__repr__; closes #169 #410 #476 #720 #731, #666 and #747 in part (delaying a channel box)
- [x] Optyx boxes store their constructor arguments, named by serialised_attrs, and lose their hand-written to_tree/from_tree and __repr__; their trees change, optyx being in no release
- [x] Slot becomes Factory (box factories such as Box, Swap, Cup, Sum and the kappa terms, type factories such as Over, Under, after toumix's ruling in T-8b7f6b9f): slots() becomes factories(), @Diagram.slot becomes @Diagram.factory, so the level attribute factory becomes its alias ar
- [x] A functor sends a box missing from ar_map to cod.Box(name, F(dom), F(cod)) and an atom missing from ob_map to the codomain's atom constructor, raising only when the codomain has no box constructor (Matrix, python.Function); ar_map and ob_map only override: an ADR completing 2026-11-16-a-functor-dispatches-by-method, a changelog entry for the KeyError that goes, tests relying on it updated
- [x] ob and Ty.Atom as factories: a built Ty is its own ar, so its factories resolve at it; the 9 ob assignments restating their base go
- [ ] The Ty classes holding only Atom = Wire (pivotal, frobenius, feedback.closed.*) go: their Wire has a body and their Ty is subclassed (Nat, Dim) before the Diagram builds its ob, so the Wire needs declaring as the Atom extension of a Ty built before the Diagram
