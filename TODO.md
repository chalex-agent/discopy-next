> cubic-dev-ai review 6194512998 on f31f0a6, six threads:
>
> 1. test/peirce/beta.py:383 [P2] two-element models only test complementary R, S pairs.
> 2. discopy/monoidal.py:3490 [P2] the `args` override is ignored for daggered composite boxes.
> 3. discopy/monoidal.py:3808 [P2] a `cod=Drawing` functor with a dict ar_map raises KeyError on an unlisted bubble.
> 4. discopy/peirce/alpha.py:538 [P2] `eliminate_double_cuts` leaves double cuts inside named cuts.
> 5. discopy/rigid.py:868 [P2] custom `args` skip the rotation of a rotated box.
> 6. discopy/peirce/formula.py:694 [P3] malformed sentence in `to_diagram`'s docstring.

- [WIP] @T-8932a954-2026-12-04 18:29 test/peirce/beta.py:383 two-element models with equal and unequal pairs
- [WIP] @T-8932a954-2026-12-04 18:30 monoidal.py:3490 given drawings reflected for a daggered box
- [WIP] @T-8932a954-2026-12-04 18:30 monoidal.py:3808 dict ar_map into Drawing falls back to to_drawing
- [WIP] @T-8932a954-2026-12-04 18:30 alpha.py:538 double cuts inside named cuts
- [WIP] @T-8932a954-2026-12-04 18:30 rigid.py:868 rotated box with given drawings
- [WIP] @T-8932a954-2026-12-04 18:30 formula.py:694 docstring sentence
