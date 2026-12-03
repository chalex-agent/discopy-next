> Compact isotopy: Reidemeister I and braided snakes as rewrite steps (#855)
>
> Left over from #706 (isotopy as gif), which covers planar isotopy (interchangers), braided and symmetric naturality (braided.Slide), the snake equations (rigid.Unsnake) and Reidemeister II and III (braided.Unbraid, Slide of a braid).
>
> What remains for compact (and ribbon) diagrams:
> - Reidemeister I: a Step that removes a twist or a curl (e.g. ribbon.Twist, or a cup and cap around a braid), with its own frames
> - the braided versions of the snake equations, i.e. snakes whose wire crosses itself, added to the search of rewrite_to / normalization and tweened in Rewrite.to_gif
>
> Each step should be a Step subclass like Unsnake and Unbraid, so that a Rewrite between two compact diagrams equal up to isotopy is made of named moves rather than a plain normalize step.

- [WIP] @agy-68307993-2026-12-03 14:53 Add Step.diagram_of, balanced.Untwist, and rewrite_to/category_of support in braided, balanced, rigid
- [ ] Add ribbon.Uncurl, ribbon.Uncross, and ribbon.BraidedUnsnake with smooth frames for Rewrite.to_gif
- [ ] Wire Reidemeister I and braided snakes into ribbon/compact rewrite_to and snake_removal/normalization
- [ ] Add unit tests, test/cat.py entries, doctests with gifs, and changelog fragment
- [ ] Run full verification gates (pytest, doctests, proptest, ruff, pflake8, ty, next-checks)
