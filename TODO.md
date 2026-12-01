> Review round 1, cubic-dev-ai on 5d71bc67 (16 findings):
>
> > 
> > 1. discopy/hopf.py:963 [cubic-dev-ai[bot]] thread-root-id=4758238343
> > [P2] `oplus` (now `|`) does not validate its operands. A plain `Dim` raises an unclear AttributeError, while `@` accepts it as the trivial module. A module over a different algebra with matching dimensions is mixed in silently. Check that every operand is a `Representation` over `self.algebra` and raise `ValueError`, as `Intertwiner.tensor` does.
> > 
> > 2. docs/adr/2026-11-30-rigs-and-polynomial-functors.md:150 [cubic-dev-ai[bot]] thread-root-id=4758238351
> > [P2] This contradicts the Decision: `direct_sum` is renamed, `CQ.__add__` is removed, and `Dims` loses its axioms. Narrow the claim to say that no arrows or behaviour are removed, or list the renames and removals explicitly.
> > 
> > ```suggestion
> > - Apart from the renames and removals listed in the Decision, every slice is an addition that can go upstream on its own.
> > ```
> > 
> > 3. discopy/matrix.py:526 [cubic-dev-ai[bot]] thread-root-id=4758238398
> > [P2] Path matrices inherit this array-based `oplus`, but their `zero` returns a formal `Sum`, so `path_matrix | path_matrix` fails while building the zero blocks. Define or reject `oplus` on the path-matrix subclass instead of inheriting this implementation.
> > 
> > 4. docs/adr/2026-11-30-rigs-and-polynomial-functors.md:71 [cubic-dev-ai[bot]] thread-root-id=4758238415
> > [P2] `CMonCategory` provides only `+` and `zero`; `Ring` adds negatives for one-object cases. Remove `-` from this list so the ADR does not imply general enriched homs have inverses.
> > 
> > 5. discopy/python/additive.py:153 [cubic-dev-ai[bot]] thread-root-id=4758238421
> > [P2] This recomputes a prefix sum for every block, making `permutation` construction quadratic in the number of blocks. Build prefix offsets once in `xs` order and look them up through `inverse`.
> > 
> > ```suggestion
> >         permuted_offsets = [0, *accumulate(len(doms[i]) for i in xs)]
> >         offsets = [permuted_offsets[inverse[block]]
> >                    for block in range(len(doms))]
> > ```
> > 
> > 6. discopy/polynomial.py:163 [cubic-dev-ai[bot]] thread-root-id=4758238442
> > [P2] A negative exponent silently returns the unit polynomial because `n * [self]` is empty. Reject negative powers instead of returning a mathematically unrelated result.
> > 
> > 7. discopy/polynomial.py:288 [cubic-dev-ai[bot]] thread-root-id=4758238453
> > [P2] `substitute` treats every carrier-typed coefficient wire as a recursive hole. A nullary constructor whose coefficient is the carrier therefore incorrectly requires a child; track recursive-hole positions rather than matching types alone.
> > 
> > 8. discopy/abc.py:447 [cubic-dev-ai[bot]] thread-root-id=4758238466
> > [P2] The new laws assume `f + g` and `zero(A, B)` stay in their hom-set, but no rule states those boundary constraints; `Ring` likewise leaves `-f` untyped. The generated Lean structure therefore accepts these operations as arbitrary `Hom` values, so add typed rules for sum, zero, and negation.
> > 
> > 9. changelog.d/amp-rigs.added.4.md:3 [cubic-dev-ai[bot]] thread-root-id=4758238479
> > [P3] This overstates the reindex coverage: `additive.Function` has no `copy` or `discard`, and `multiplicative.Function` has no `merge`. Only swap and permutation apply to both. Say copy and discard for multiplicative, and merge for additive.
> > 
> > ```suggestion
> > that moves values without looking at them: every swap and permutation of either is one, as are the
> > copies and discards of a multiplicative function and the merges of an additive one.
> > ```
> > 
> > 10. changelog.d/amp-rigs.fixed.md:2 [cubic-dev-ai[bot]] thread-root-id=4758238493
> > [P3] This entry says the zero channel is "found by the laws" of `abc.CMonCategory`, but `Channel.zero` is now an explicit classmethod that builds the zero tensor directly. The laws only constrain it. Reword the second line so it describes the fix, not the derivation, e.g. "now gives the zero channel, the unit of the sum that `abc.CMonCategory` requires of channels, which inherit those laws from `Matrix`."
> > 
> > ```suggestion
> > +as the unit of the sum that `abc.CMonCategory` requires of channels, which inherit those laws from `Matrix`.
> > ```
> > 
> > 11. discopy/polynomial.py:154 [cubic-dev-ai[bot]] thread-root-id=4758238507
> > [P3] The docstring says `tensor` with no polynomial returns the unit, but `reduce(..., others, self)` returns `self` when `others` is empty. Either fix the docstring or make the empty case return `type(self).unit()`.
> > 
> > 12. discopy/lean.py:155 [cubic-dev-ai[bot]] thread-root-id=4758238523
> > [P3] `Term` defines `__add__` but not the `__radd__` that `CMonCategory` provides for `sum`, so `sum([f, g])` or `0 + f` on a symbolic term raises a bare `TypeError` instead of compiling. Add a matching `__radd__` that returns `self` for `0`.
> > 
> > ```suggestion
> >     def __add__(self, other):
> >         return apply("__add__", (self, other), {}, self.sort)
> > 
> >     def __radd__(self, other):
> >         return self if other == 0 else NotImplemented
> > ```
> > 
> > 13. docs/adr/2026-11-30-rigs-and-polynomial-functors.md:85 [cubic-dev-ai[bot]] thread-root-id=4758238532
> > [P3] Floats are not rings: IEEE addition and multiplication fail associativity and distributivity under rounding. Qualify the claim, or classify floats as approximate scalars, so the ADR's 'strongest implemented structure' is accurate.
> > 
> > ```suggestion
> >   the integers and complex numbers are `Ring`s, while floats are a `Ring` only up to rounding. A field is not a class of `abc`, so no
> > ```
> > 
> > 14. discopy/scalar.py:100 [cubic-dev-ai[bot]] thread-root-id=4758238548
> > [P3] `Scalar.strategy` swallows all keyword arguments with `**_`, which conflicts with the `Testable.strategy` contract for terminal strategies. Declare the parameters it accepts explicitly, e.g. `dom=None, cod=None`, as `group.py` does.
> > 
> > ```suggestion
> >     def strategy(cls, dom=None, cod=None):
> > ```
> > 
> > 15. discopy/scalar.py:64 [cubic-dev-ai[bot]] thread-root-id=4758238564
> > [P3] The `Max` example assigns `max` and `min` without `staticmethod`. This is only safe for builtins, and a plain Python function would bind to the instance. Wrap them in `staticmethod(...)` to match `Tropical` and `Viterbi`.
> > 
> > ```suggestion
> >     add, mul, zero_value, one_value = staticmethod(max), staticmethod(min), 0, 1
> > ```
> > 
> > 16. discopy/polynomial.py:123 [cubic-dev-ai[bot]] thread-root-id=4758238579
> > [P3] The generated repr uses `Polynomial(monomials=...)`, but this initializer accepts only positional varargs, so `eval(repr(polynomial))` raises `TypeError`. Add a repr that emits positional monomials or accept the generated keyword form.

- [WIP] @T-8b7f6b9f-2026-12-01 17:35 ADR and changelog wording: renames listed, - on Ring only, floats up to rounding, reindex coverage, Channel.zero (threads 2, 4, 9, 10, 13)
- [WIP] @T-8b7f6b9f-2026-12-01 17:35 oplus: Matrix.oplus dispatches to self.tensor, Representation.oplus checks its operands (threads 1, 3)
- [WIP] @T-8b7f6b9f-2026-12-01 17:35 additive.Function.permutation offsets in linear time (thread 5)
- [WIP] @T-8b7f6b9f-2026-12-01 17:35 polynomial: negative powers rejected, carrier not in coefficients, tensor docstring, repr (threads 6, 7, 11, 16)
- [WIP] @T-8b7f6b9f-2026-12-01 17:35 abc: typed rules for the sum, the zero and the negative, ABC.lean regenerated (thread 8)
- [WIP] @T-8b7f6b9f-2026-12-01 17:36 scalar: strategy signature, staticmethod in the Max example (threads 14, 15)
- [WIP] @T-8b7f6b9f-2026-12-01 17:36 lean.Term.__radd__: answer, nothing sums a Term (thread 12)
