> Review round on cubic-dev-ai's review 6115988466 of 0b5f8c8c:
>
> > 1. changelog.d/amp-proptest-quantum-optyx.added.md:1 — The fragment covers only the matrix enrollment. It should also mention the user-facing API changes: optional `kraus` on `optyx.Channel`, `Ty.single()` returning non-classical names unchanged (a behaviour change, so `.changed`), and the new `CQ.is_atomic`.
> >
> > 2. discopy/optyx/core/diagram.py:803 — `Box.strategy` ignores `types` whenever `dom` or `cod` is omitted: `gates` includes sample boxes with bit boundaries even when `types` restricts boundaries to modes. Draw from `gates` only when `types` is None, or otherwise filter the gates by the requested `types`.
> >
> > 3. discopy/optyx/channel.py:2473 — `Diagram.box_factory = Channel` changes the positional signature that generic code uses. `box_factory(name, dom, cod)` now binds `dom` to `kraus`, and `Box.from_args`/`bubble` pass `args=`, which `Channel.__init__` does not accept. Consider keeping a `(name, dom, cod)`-compatible factory for generic callers, or making `Channel` accept the `args` and `dom`/`cod` forms.

- [x] changelog: fragments for kraus default, Ob.single and CQ.is_atomic
- [x] optyx core Box.strategy respects types
- [x] optyx channel box_factory signature
