> Cubic review 6133115931 on edfc2a89:
>
> > **discopy/optyx/term.py** (4755517256): P1: This change removes the public `Digging` and `Laxator` names, so importing `discopy.optyx.term` through the existing test and documented API raises `ImportError` during collection. Restore the two `Term` extensions (they can retain `Box`'s `NotImplementedError` optical image) before exporting the module.
> >
> > **discopy/optyx/channel.py** (4755517301): P1: Generic serialization does not preserve `Encode.internal_states`: a tuple of plain lists becomes one nested list after JSON round-trip, so inflated channels use malformed internal-state amplitudes. Keep the explicit list-of-lists tree encoding and convert it back to a tuple of lists, or add equivalent normalization to the generic serializer.
> >
> > **discopy/cat.py** (4755517316): P1: `rebuild` now forwards derived `dom` fields into constructors that already derive and pass `dom` themselves. This makes `closed.monoidal.Constant` and similar term boxes fail on `dagger()`/boundary rebuild; exclude constructor fields that are internally supplied, or let those constructors receive the rebuilt boundary without supplying it again.
> >
> > **discopy/neural/propagation.py** (4755517325): P1: `Network.Trace` is no longer defined after the structural feedback boxes were removed, so propagation raises `AttributeError` instead of building the feedback diagram. Restore the structural-box declaration (and its `feedback` import) before calling `Network.Trace`.
> >
> > **discopy/testable.py** (4755517335): P2: Legacy assignments of `None` are silently ignored, so `SomeLevel.box_factory = None` cannot disable an inherited factory as the compatibility layer promises. Test for the attribute's presence rather than its value when resolving the legacy name.
> >
> > **discopy/symmetric.py** (4755517350): P2: `Permutation.premises` does not preserve custom object slots for natural-number domains. Use the owning diagram's `self.ob.Nat(1)` so the generated `permuting` rule remains at the same level.
> >
> > **discopy/symmetric.py** (4755517366): P2: `swaps` drops custom object levels when `doms` is omitted. Build the default sequence through `cls.ob.Nat`, as `permutation` and `from_permutation` already do.
> >
> > **discopy/peirce/beta.py** (4755517383): P2: Daggered flagged cuts now lose their declared flags when represented or serialized. The inherited generic `Box` methods read `is_deterministic`/`is_affine`, which are intentionally false for daggers, instead of the raw declarations; retain beta `Cut`’s flag-aware repr/tree handling or serialize the raw `deterministic` and `affine` fields.
> >
> > **discopy/monoidal.py** (4755517398): P2: `Functor.default` assumes every non-box generator contains a wire with a `.name`, but `Functor.__call__` sends an unmapped `Nat(1)` here. Applying an otherwise empty functor to `Nat(1)` therefore raises `AttributeError`; handle `Nat` before dereferencing `wire.name` and delegate it to the base default.
> >
> > **discopy/feedback/closed/balanced.py** (4755517416): P2: This removes the module-level `Exp` export that existed before the refactor. Keep the compatibility binding, because `export(__name__)` cannot recreate this non-factory class.
> >
> > **discopy/lambek/pregroup.py** (4755517432): P2: `export(__name__)` makes legacy factory assignments ineffective after import. Clear the affected factory cache when assigning `*_factory`, or otherwise preserve the documented ability to replace a slot through its deprecated name.
> >
> > **discopy/linear/symmetric.py** (4755517452): P2: `export(__name__)` does not export the term classes because the local `TermBase` is not a factory level. Consequently `discopy.linear.symmetric.Variable`, `Constant`, and `Application` are missing, so existing imports and serialized-name lookup for these public classes fail; bind the generated `TermBase` classes before exporting.
> >
> > **discopy/closed/monoidal.py** (4755517473): P2: This drops support for codomains that provide `ev` without inheriting `ClosedMonoidalCategory`: `Eval` now bypasses the direct `self.cod.ev(...)` path and can be treated as an unmapped box. Preserve the explicit `Eval`/`Coeval` mapping for any codomain exposing `ev`, or broaden the rule-based check to match that contract.
> >
> > **test/quantum/gates.py** (4755517549): P3: This assertion changes the test to verify generic fallback mapping, but the docstring still says the functor does not map the rotation. Update the test description to explain the fallback behavior so it does not mislead readers about the contract.

- [ ] optyx/term.py: restore Digging and Laxator
- [ ] optyx/channel.py: Encode.internal_states round-trips through its tree
- [WIP] @T-6271be71-c7d7-4ae7-bf06-85bc2b06ce22-2026-12-01 16:32 cat.py: rebuild forwarding dom into constructors that derive it
- [ ] neural/propagation.py: Network.Trace
- [WIP] @T-6271be71-c7d7-4ae7-bf06-85bc2b06ce22-2026-12-01 16:35 testable.py: a legacy assignment of None counts
- [ ] symmetric.py: Permutation.premises and swaps on the level's Nat (already fixed, reply)
- [ ] peirce/beta.py: a daggered Cut keeps its flags in repr and tree
- [WIP] @T-6271be71-c7d7-4ae7-bf06-85bc2b06ce22-2026-12-01 16:33 monoidal.py: Functor.default on Nat(1)
- [WIP] @T-6271be71-c7d7-4ae7-bf06-85bc2b06ce22-2026-12-01 16:34 feedback/closed/balanced.py: Exp export
- [WIP] @T-6271be71-c7d7-4ae7-bf06-85bc2b06ce22-2026-12-01 16:36 lambek/pregroup.py: legacy factory assignment after export
- [ ] linear/symmetric.py: export Variable, Constant, Application
- [ ] closed/monoidal.py: Eval into a codomain with ev but no closed level
- [ ] test/quantum/gates.py: docstring of the fallback test
- [ ] cubic 6135602977 symmetric.py: Diagram.permute keeps its swaps
- [ ] cubic 6135602977 changelog: braided categories do not derive permuting
- [ ] cubic 6135602977 monoidal.py: functor_factory keyword as a deprecated alias
- [ ] cubic 6135602977 changelog: a factory builds the subclass a level needs
- [ ] toumix: Exp and Product are factories, so feedback.closed.{monoidal,symmetric,markov}.Ty go
- [ ] toumix: every level its own Wire, ribbon and compact included, old trees cast to it
- [WIP] @T-6271be71-c7d7-4ae7-bf06-85bc2b06ce22-2026-12-01 16:42 test/cat.py: the BROKEN dagger list of test_every_box is stale
