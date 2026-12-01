> Review round 1 of #763: cubic-dev-ai's review 6129073277 on 16b012ac, 33 threads (https://github.com/rel-int/discopy-next/pull/763#pullrequestreview-6129073277), quoted:
>
> > 1. discopy/stream.py:589 [cubic-dev-ai[bot]] thread-root-id=4752375530
> > [P1] `Stream.Equation` removes the public `Stream.equation_factory` entry point without installing a deprecation alias. Existing stream laws calling the old method now raise `AttributeError`; retain a warning-emitting `equation_factory` alias.
> > 
> > 2. discopy/optyx/utils/misc.py:60 [cubic-dev-ai[bot]] thread-root-id=4752375544
> > [P1] This tuple return breaks JSON `to_tree`/`from_tree` round-trips for multi-photon internal states. Normalize nested list states during `Create.from_tree` or otherwise preserve the tuple shape before reconstruction.
> > 
> > 3. discopy/markov.py:839 [cubic-dev-ai[bot]] thread-root-id=4752375559
> > [P1] Ordinary `Function` boxes do not define `rule`, so mapping one now raises `AttributeError` before the structural-function handling runs. Use `getattr(other, "rule", None)` in both guards so only rule-bearing `Copy`/`Discard` slots bypass native function mapping.
> > 
> > 4. discopy/linear/symmetric.py:163 [cubic-dev-ai[bot]] thread-root-id=4752375570
> > [P1] Bind the symmetric term base to `Ty` as well. Without that binding, `Ty.__call__` continues using `linear.monoidal.TermBase.Kappa`, so lambdas created through `linear.symmetric.Ty` do not produce `linear.symmetric.Kappa` terms.
> > 
> > ```suggestion
> > Diagram.TermBase = Ty.TermBase = TermBase
> > ```
> > 
> > 5. discopy/frobenius.py:1044 [cubic-dev-ai[bot]] thread-root-id=4752375617
> > [P1] This change removes `frobenius.Feedforward` while `discopy.optyx.channel` still subclasses it, so importing the optyx channel module raises `AttributeError`. Keep the structural feedback classes declared/exported at this level or update every remaining consumer to the new slot.
> > 
> > 6. discopy/cat.py:1734 [cubic-dev-ai[bot]] thread-root-id=4752375630
> > [P1] Use the functor instance's domain for rule lookup. With a custom `dom` passed to the base `Functor`, this class-level lookup misses the source rule and structural generators such as `Braid` are mapped as generic boxes.
> > 
> > ```suggestion
> >                     self.dom, rule.name, None), Rule)\
> > ```
> > 
> > 7. discopy/optyx/core/zx.py:486 [cubic-dev-ai[bot]] thread-root-id=4752375646
> > [P1] The new generic serialization makes `And` and `Or` unreadable because `Box.fields` unconditionally reads their nonexistent `time_step` attribute. Remove `time_step` from both `serialised_attrs` tuples unless these boxes are made actual feedback boxes.
> > 
> > 8. discopy/tensor.py:293 [cubic-dev-ai[bot]] thread-root-id=4752375656
> > [P2] Renaming these public methods removes the legacy `Tensor.cup_factory` and `Tensor.spider_factory` API without compatibility aliases. Preserve both names through deprecated forwarding descriptors (and emit `DeprecationWarning`) so existing tensor evaluation code continues to work.
> > 
> > 9. discopy/stream.py:714 [cubic-dev-ai[bot]] thread-root-id=4752375665
> > [P2] The new lookup drops support for categories that still provide only `box_factory`, despite the refactor promising readable and assignable legacy factory names. Fall back to the legacy attribute, preserving its deprecation warning, when `Box` is unavailable in both `sequence` and `up_to_memory`.
> > 
> > 10. discopy/python/function.py:97 [cubic-dev-ai[bot]] thread-root-id=4752375673
> > [P2] This rename removes `Function.equation_factory` without installing a deprecated compatibility alias, so existing callers break with `AttributeError` despite the PR's legacy-name guarantee. Keep a deprecated wrapper for `equation_factory` that warns and delegates to `Equation`.
> > 
> > 11. discopy/monoidal.py:1948 [cubic-dev-ai[bot]] thread-root-id=4752375683
> > [P2] `Diagram.equation_factory` is no longer available, breaking existing callers during this factory refactor. Preserve a warning-emitting `equation_factory` alias for `Diagram.Equation`, including assignment compatibility if that legacy contract applies.
> > 
> > 12. discopy/hypergraph.py:757 [cubic-dev-ai[bot]] thread-root-id=4752375693
> > [P2] These replacements remove the public `Hypergraph.cup_factory` and `Hypergraph.cap_factory` names without deprecated aliases. Existing callers now raise `AttributeError`; retain warning-emitting aliases while exposing `Cup` and `Cap`.
> > 
> > 13. discopy/cmap.py:880 [cubic-dev-ai[bot]] thread-root-id=4752375706
> > [P2] These plain `CMap` factory names have no legacy aliases, so existing callers now fail with `AttributeError` rather than receiving the promised `DeprecationWarning` and forwarding to `Equation`, `Cup`, or `Cap`. Add deprecated forwarding descriptors or wrappers for all three names.
> > 
> > 14. discopy/optyx/core/diagram.py:1341 [cubic-dev-ai[bot]] thread-root-id=4752375716
> > [P2] This changes the serialized schema for `Scalar` without preserving old trees: any diagram persisted before this PR with a `Scalar` stores `data`, but the generic loader now requires `scalar` and cannot reconstruct it. Keep `from_tree` compatible with both `data` and `scalar` (and retain the legacy tree shape where compatibility is required).
> > 
> > 15. discopy/interaction.py:376 [cubic-dev-ai[bot]] thread-root-id=4752375726
> > [P2] This rename removes `Diagram.equation_factory` without a deprecated compatibility alias; unlike declared `Factory` slots, ordinary `Equation` methods do not install `Legacy`, so existing callers now fail with `AttributeError`. Preserve `equation_factory` through a warning-emitting forwarding descriptor that also handles legacy assignments, and apply the same compatibility layer to the other renamed methods.
> > 
> > 16. discopy/cat.py:1742 [cubic-dev-ai[bot]] thread-root-id=4752375733
> > [P2] `image` now applies the missing-generator fallback to bubbles too, so an unmapped bubble loses its `args` and `method` and becomes a plain box. Restrict `default` to zero-arity boxes or preserve the bubble when mapping it.
> > 
> > 17. discopy/balanced.py:261 [cubic-dev-ai[bot]] thread-root-id=4752375748
> > [P2] This removes `Twist.__repr__`, changing the public representation of daggered twists and failing the existing exact-representation test. Restore the custom representation (or preserve the same dagger-chain format in the shared representation).
> > 
> > 18. discopy/kleisli/additive.py:288 [cubic-dev-ai[bot]] thread-root-id=4752375769
> > [P2] This rename removes the public `Channel.equation_factory` API without a compatibility alias. Preserve `equation_factory` as a deprecated forwarding alias to `Equation`, so existing callers continue to work while migrating.
> > 
> > 19. docs/adr/2026-11-25-closed-is-a-package.md:42 [cubic-dev-ai[bot]] thread-root-id=4752375783
> > [P2] This ADR now documents a `frobenius.Diagram.TermBase` alias that the implementation does not install. Restore the explicit `markov.Diagram.TermBase` assignment, or update this sentence to describe the inherited symmetric term base; otherwise users following the ADR will get different term semantics than stated.
> > 
> > 20. discopy/optyx/channel.py:1726 [cubic-dev-ai[bot]] thread-root-id=4752375797
> > [P2] This base serialization schema overrides the free channel box schema and drops `data`, `args`, and `method` during tree round-trips. Give `Box` its own complete `serialised_attrs` (including those constructor parameters and the channel fields it needs).
> > 
> > 21. discopy/quantum/gates.py:669 [cubic-dev-ai[bot]] thread-root-id=4752375807
> > [P2] This inheritance change makes `ControlledRotation` inherit the generic structural arguments, so `CRz`, `CRx`, and `CU1` lose their atoms: their phase and numeric fields are filtered out by `Box.atoms()`. Preserve the controlled gate in `ControlledRotation.__getnewargs__` or override its atom traversal.
> > 
> > 22. docs/adr/2026-11-30-a-functor-sends-a-missing-generator-to-its-namesake.md:22 [cubic-dev-ai[bot]] thread-root-id=4752375821
> > [P2] This decision is too broad for rule-based generator boxes: `Functor.__call__` maps them through the codomain rule operation before the `cod.Box` default. Qualify the `cod.Box` rule to distinguish rule-based boxes, otherwise this ADR documents behavior that users will not observe for `Cup`, `Cap`, and `Eval`.
> > 
> > ```suggestion
> > A functor sends a box missing from its `ar_map` to its codomain's matching constructor: rule-based boxes use the codomain operation, and other boxes use
> > its `Box` with the same name, the same data and the image of its boundary, `cod.Box(name, F(dom), F(cod), data=data)`. An
> > atom missing from its `ob_map` goes to the atom of its codomain with the same name and the image of its colours.
> > ```
> > 
> > 23. discopy/para.py:232 [cubic-dev-ai[bot]] thread-root-id=4752375845
> > [P2] This rename removes `Symmetric.equation_factory` without the deprecated forwarding alias promised for legacy factory names. Keep `equation_factory` readable as a warning-emitting alias to `Equation` so existing parametric-category clients do not break.
> > 
> > 24. discopy/optyx/classical.py:801 [cubic-dev-ai[bot]] thread-root-id=4752375857
> > [P2] `BinaryMatrix` stores the caller’s mutable/NumPy matrix as its serialized constructor field even though `BinaryMatrixBox` has already copied it. Mutating the input can make `repr` and `to_tree` disagree with the channel, while NumPy inputs can make `eval(repr(...))` fail; store a detached canonical copy instead.
> > 
> > ```suggestion
> >         self.matrix = np.asarray(matrix).tolist()
> > ```
> > 
> > 25. discopy/abc.py:218 [cubic-dev-ai[bot]] thread-root-id=4752375872
> > [P2] These replacements bypass the documented `Category.equation_factory` extension point: subclasses overriding it now have inherited axioms call the new base `Equation`, silently losing quotient semantics. Preserve existing overrides through a deprecated compatibility/dispatch path while introducing `Equation`.
> > 
> > 26. discopy/optyx/photonic.py:346 [cubic-dev-ai[bot]] thread-root-id=4752375883
> > [P2] These new declarations drop compatibility with serialized trees emitted before this PR: `Box.from_tree` now requires fields such as `n` or `value`, while those trees only contain the old `dom`/`data` representation handled by the removed class-specific loaders. Preserve legacy field mapping in `from_tree` (or otherwise accept the old tree shape) before relying solely on the generic serializer.
> > 
> > 27. discopy/dataflow/symmetric.py:275 [cubic-dev-ai[bot]] thread-root-id=4752375898
> > [P2] This replacement drops the public `Wire.head_factory` and `Wire.tail_factory` names without compatibility aliases. Preserve those names as deprecated aliases so existing dataflow wire extensions do not fail after the refactor.
> > 
> > ```suggestion
> > Wire.Head, Wire.Tail = HeadOb, TailOb
> > Wire.head_factory, Wire.tail_factory = HeadOb, TailOb
> > ```
> > 
> > 28. discopy/dataflow/symmetric.py:622 [cubic-dev-ai[bot]] thread-root-id=4752375911
> > [P2] This direct replacement removes the public `Diagram.hypergraph_factory` compatibility name. Add a deprecated alias alongside `Diagram.Hypergraph` so code using the legacy factory continues to resolve.
> > 
> > ```suggestion
> > Diagram.Hypergraph = Hypergraph
> > Diagram.hypergraph_factory = Hypergraph
> > ```
> > 
> > 29. discopy/braided.py:322 [cubic-dev-ai[bot]] thread-root-id=4752375926
> > [P2] This removes the existing public `braided.Term` alias without a deprecation path. Keep the union alias after exporting the generated term classes so existing imports continue to work.
> > 
> > ```suggestion
> > export(__name__)
> > Term = Variable | Constant | Application | Kappa
> > ```
> > 
> > 30. discopy/optyx/qubits.py:985 [cubic-dev-ai[bot]] thread-root-id=4752375946
> > [P2] Existing serialized trees for these boxes no longer load: the old decoders accepted `dom`/`cod` or `data`, but generic `Box.from_tree` now requires fields such as `n`, `phase`, or `value`. Preserve compatibility aliases in `from_tree` before removing the custom decoders.
> > 
> > 31. discopy/optyx/core/zx.py:314 [cubic-dev-ai[bot]] thread-root-id=4752375955
> > [P2] Adding `__getnewargs__` makes ZX spiders look structural to `Box.atoms`, so their atom set is silently empty because their constructor arguments are integers and a phase. Declare the constructor fields with `serialised_attrs` instead, which preserves generic tree reconstruction without changing atom discovery.
> > 
> > ```suggestion
> >     serialised_attrs = ("n_legs_in", "n_legs_out", "phase")
> > ```
> > 
> > 32. CONTRIBUTING.md:125 [cubic-dev-ai[bot]] thread-root-id=4752375965
> > [P3] This sentence is grammatically ambiguous because `category` is one member, not multiple members. Say that `.pylintrc` declares the `category` member that a `NamedGeneric` subscript sets.
> > 
> > ```suggestion
> > declares the `category` member that a `NamedGeneric` subscript sets and lets `hypothesis.strategies`
> > ```
> > 
> > 33. changelog.d/amp-generators.changed.md:11 [cubic-dev-ai[bot]] thread-root-id=4752375977
> > [P3] Fix the verb and clarify the serialization claim: `serialised_attrs` names the constructor arguments, rather than “which its `serialised_attrs` name.”

- [WIP] @T-6271be71-c7d7-4ae7-bf06-85bc2b06ce22-2026-12-01 10:14 Legacy names that were methods or plain attributes, not factories (threads 1 8 10 11 12 13 15 18 23 25 27 28): equation_factory, cup/cap/spider_factory, head/tail_factory, hypergraph_factory read and assign with a DeprecationWarning, as the changelog promises
- [ ] linear.symmetric binds Ty.TermBase (4) and braided.Term comes back (29)
- [ ] Functor: rule lookup on self.dom (6), Function boxes with no rule under markov (3); check bubbles keep their args (16)
- [ ] optyx and quantum serialisation and atoms: And/Or time_step (7), channel Box serialised_attrs (20), BinaryMatrix copy (24), ZX spider and ControlledRotation atoms (21 31)
- [ ] Answer the rest with their trace: Feedforward exists (5), Twist repr (17), optyx trees change by ruling (14 26 30), stream Box lookup (9), ADR and prose wording (19 22 32 33)
