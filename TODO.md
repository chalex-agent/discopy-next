> cubic-dev-ai review of 4a4ff627 (https://github.com/rel-int/discopy-next/pull/924#pullrequestreview-6180968174):
>
> > [P1] `binder` does not validate that the function has one parameter per wire, so a multi-wire fixpoint can silently bind only a prefix and construct a term with the wrong codomain.
> > [P2] `Ob.to_tree` now emits `variable`, but `Ob.from_tree` still ignores it.
> > [P2] Using `or` here changes a valid empty wire name into `x0`.
> > [P2] `name_box` preserves existing output names, but this line unconditionally overwrites the composite codomain boundary.
> > [P3] changelog run-on sentence; [P3] changelog comma splice.
> > [P3] `wire_label` drops an empty-string variable name.

- [x] Ty.binder checks one parameter per wire, as Ty.feedback does
- [ ] Ob.from_tree restores the variable
- [ ] Diagram.name_wires keeps the codomain names its boxes keep
- [ ] Changelog fragments split into plain sentences
- [ ] Empty-string names (cat.py:2780, config.py:113): declined, a variable name is an identifier and None is no name
