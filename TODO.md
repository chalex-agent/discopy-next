> Implement discopy-next#561 (USER's ruling of 11-16): braided, pivotal, ribbon and compact each get a plumbing class, the way symmetric has `Permutation` in `symmetric.Layer.plumbing`.
>
> Design settled with USER live today (12-02), write it as the brief on #561 first:
> - `BraidWord` (braided): Garside left normal form, Δ^k then simple braids, each simple braid a `Permutation`; equality is equality of normal forms. `braided.Braid` stays the atomic crossing.
> - `TemperleyLieb` (pivotal): an oriented non-crossing matching of boundary points; no closed loops, so the matching is the whole normal form.
> - `Tangle` (ribbon), USER picked option 1: a word in crossings, cups, caps and twists, normalised by sound cheap rewrites (twist merging, zigzag/snake removal, Garside on braid-only segments). `==` is sound but incomplete (True means equal, False does not prove different); the docstring says so. Absorbs `BraidWord` and `TemperleyLieb`.
> - `Brauer` (compact): an oriented perfect matching of boundary points, no loops, twist trivial. Absorbs `Permutation` and `Tangle`.
> - Adjacent plumbing in a layer composes into one value, as `foliation` does for `Permutation`.
> - Order with #514 (draft, symmetric.Functor dispatching on the codomain's level): build on `main` now; a functor maps each plumbing by one call on its codomain, by level, as #514 does for symmetric; whichever lands second follows the other.
>
> One pull request per level.

- [x] `ribbon.Tangle`: generators in a form by sound rewrites, `==` sound not complete, said so
- [x] `ribbon.Layer.plumbing`; `foliation` fuses runs of braids, cups, caps, twists, braid words and matchings into one tangle
- [x] `ribbon.Functor` maps a tangle into a free ribbon codomain by one value
- [x] tests: against the toric code (hopf); changelog fragment
