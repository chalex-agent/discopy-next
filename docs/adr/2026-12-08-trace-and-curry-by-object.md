# Trace and curry by object

## Context

The laws of `TracedCategory` and `ClosedMonoidalCategory` in `discopy.abc` counted the wires
they trace or curry, e.g. `f.trace(len(mem))` and `f.curry(len(exponent))`, and sliced
objects by that count. That holds only where an object is a list of wires. An object of
`python.rig.Function` is a sum of rows, whose length and slices exist only on a single row,
so its trace and its currying failed 18 laws of the property matrix on sums, though the
category declares both structures on every object. The review of the
[Python rig category](2026-12-08-python-rig-category.md), in [the thread of the
merge](https://ampcode.com/threads/T-fa2f5638-2c19-4af2-b652-d250f928802b), offered two ways
out: state the laws by object, or keep the closed traced structure on single rows. daydream6728
ruled on 2026-12-08: "Go with (a): trace and curry by object".

## Decision

- The trace and currying laws of `abc` pass the object they trace or curry, and the domain
  of the result, as keywords: `f.trace(dom=x, cod=y, mem=m)` and `f.curry(dom=x,
  exponent=e)`, as the feedback laws already did. No law takes a length or a slice.
- `curry` takes the keyword form `dom`, `exponent` beside its positional form `(n, left)`,
  the two exclusive, as the trace takes `dom`, `cod`, `mem`: `ClosedMonoidalCategory.
  exponent_form` adds it to a `curry` defined in the positional form, as
  `FeedbackCategory.keyword_form` does for a trace, and a `curry` that takes `exponent` itself
  is left as it is.
- A category whose objects are not lists of wires implements the keyword forms itself, e.g.
  `python.rig.Function`, which factors a sum out of a product.

## Consequences

- Every existing trace and curry keeps its positional form: the keyword form calls it with the
  size of the object, its `memory_size`.
- A law that draws an atomic memory or exponent, e.g. `trace_naturality_left` or
  `currying_left`, still states it, now as an object.
- `discopy.lean` still skips `TracedCategory` and `ClosedMonoidalCategory`, now because their
  laws call methods with keywords it has no Lean name for.

## Status

Accepted on 2026-12-08, carried out on the branch `amp/python-rig`.
