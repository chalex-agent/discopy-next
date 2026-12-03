> cubic-dev-ai review 6179892211 on 98a6ff87 (https://github.com/rel-int/discopy-next/pull/902#pullrequestreview-6179892211):
>
> > 1. discopy/feedback/markov.py:105 [P2] `Ty.fix` does not enforce that the recursive expression has type `self`, so fixing the unit type can produce a term of an unrelated doubled codomain. Reject mismatched `expression.cod` before constructing the duplicated body.
> > 2. discopy/feedback/__init__.py:1297 [P3] `atoms()` drops daggered boxes with a `term_name`, even though `__str__` does not print their term name. Keep daggered named boxes as atoms by applying the same `not self.box.is_dagger` condition here.

- [WIP] @T-a455b24e-2026-12-03 22:42 Ty.fix rejects an expression not of its type (finding 1)
- [WIP] @T-a455b24e-2026-12-03 22:42 Constant.atoms keeps a daggered box with a term_name (finding 2)
