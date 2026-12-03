> toumix answered live in Puck. Build these, one PR per decision or cluster, following the repo's rules as before:
>
> 1. #410 #666 #747 #804 #810 #731: (a) as the #773 ADR is written. __init__ takes the fields; the old name (BBS, Z, Not, ...) becomes a builder function.
> 2. #720: (a) no dagger. Raise AxiomError like Curry and declare the law failing.
> 3. #812 + #314 last box + #809 string half: (a) function amplitudes compare by identity (equality is intensional, per #457); boxes with readable data get readable strings.
> 4. #476: (a) the dagger is EmbeddingTensor(o, i), with arrays checked up to 4.
> 5. #813 + #807: (b) not your recommendation. Make cups and spiders structural, with the type naming its Frobenius structure.
> 6. #831 + rest of #814: (a) give Channel CQ versions: classical plus doubled quantum.
> 7. #420 + #314 box 1: (a) the usual positive channels; ZBox.conjugate conjugates the amplitude.
> 8. #662 #801 #803 (+ #769 second half): (a) both follow abc.FeedbackCategory; Circuit gets its own feedback; loops evaluate through stream.
> 9. #843: (a) raise a named error; dataflow laws are read on delayed feedbacks only; pass mem=F(M).
> 10. #700: (a) close it. A kappa raises on a type of an incomparable level, per the 2026-11-21 ADR.
> 12. #866: (a) add a then_is_tensor law, checked by the matrix and compiled to Lean.
> 13. #624: (a) print repr(value).
> 15. #717: (a) Monad takes a comparison; Subdistribution uses isclose.
> 16. #115: (a) default False below markov; unitaries stay affine; a bubble follows the default.
> 17. #402 #536 #541: (b) fix all three.
> 18. #546: his own answer, which is neither option. Share the n-wire trace in abc.TracedCategory, not utils.
> 19. #576: (a) keep it as a documented limit.
> 20. #857: (a) draw the halo in the region's colour.
> 22. #348: (a) exempt ClassicalFunctionBox in get_max_dim_for_box.
> 23. #344: (a) prepare and check |0>_L.
> 25. #664: (a) draw non-default state/effect boxes on the memory wire.
> 26. Close #238, #257 and #802; file #257's remainder (a JAX Interferometer) as a feature issue.

- [WIP] @T-5beb02ee-2026-12-03 14:41 Rewriter keeps a topological index so is_convex reads the bound, closing #402
- [WIP] @T-5beb02ee-2026-12-03 14:41 scan_types is incremental: a composition or tensor scans only the ports it adds, closing #536
- [WIP] @T-5beb02ee-2026-12-03 14:41 The n-wire trace of a diagram builds its nest in one pass, closing #541
