> toumix (live, 12-02), revising the no-loops point of the #561 ruling: "ok makes sense, it does fix more issues than it creates so let's go with scalars inside the plumbing!"
>
> - Plumbing becomes the whole free X-category on no boxes, so `compose` of two plumbing values is total: no run stops at a loop, `Cap >> Cup` fuses into one plumbing value.
> - `Brauer`: matching plus a multiset of atomic types, one per closed loop (symmetric, so orientation and position do not matter).
> - `TemperleyLieb`: matching plus, per region of the strip, a multiset of rooted trees of loops labelled (atom, orientation), clockwise and anticlockwise distinct (pivotal, not spherical); canonical tree encoding (AHU).
> - `Tangle`: loops stay in the word as cup then cap; rewrites stay sound; loops that split off as scalars can reuse the TL forest. `BraidWord` unchanged.
> - Docstrings of the three say closed loops are formal scalars kept as data, never evaluated. Functors map a loop through its cup and cap. Draw loops in the plumbing band. Add loops to the sampled terms of the property matrix and of the hypergraph cross-checks.
>
> toumix also: "permutation, function and cofunction have no scalars but the existing cospan is also affected: the cospan legs are no longer jointly surjective, not sure if we ever assumed that". Find every place in the library (cospan, hypergraph, frobenius, functors, equality, drawing) that assumes a cospan's legs are jointly surjective, and report them with file:line. Fix what is a bug; if one needs a design call, ask it on its PR with a default.

- [WIP] @amp-T-a65aea29-2026-12-02 18:28 `pivotal.TemperleyLieb`: matching plus a forest of loops per region, AHU-canonical; `compose` total
- [WIP] @amp-T-a65aea29-2026-12-02 18:29 `compact.Brauer`: matching plus a multiset of atomic loops
- [ ] `ribbon.Tangle`: loops stay as cap then cup, docstring; functors map a loop through its cup and cap
- [ ] drawing: loops in the plumbing band
- [ ] loops in the sampled terms of the property matrix and of the hypergraph cross-checks
- [ ] audit: every place assuming a cospan's legs are jointly surjective, with file:line; fix the bugs
- [ ] changelog fragment
