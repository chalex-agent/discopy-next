> Review round 1 of cubic-dev-ai on 5afd5405 (https://github.com/rel-int/discopy-next/pull/838#pullrequestreview-6139250244):
>
> > 1. test/closed/monoidal.py:416 [cubic-dev-ai[bot]] thread-root-id=4760312883
> > [P2] The replacement no longer checks that a categorial type rejects a monoidal wire. Add the deleted `lambek.categorial.Ty` deserialization case to this cross-level rejection test so a regression in that level cannot pass unnoticed.
> > 
> > 2. changelog.d/amp-strict-levels.changed.md:7 [cubic-dev-ai[bot]] thread-root-id=4760312893
> > [P2] This overstates the serialization break: same-level trees still load, while only trees or pickles containing types or wires from multiple levels fail. Qualify the sentence by the mixed-level contents, matching the pickle behavior described in the PR.
> > 
> > ```suggestion
> > A tree or pickle holding types or wires from two levels no longer loads.
> > A pickle naming types from its own level remains supported. A functor
> > ```
> > 
> > 3. changelog.d/amp-strict-levels.changed.md:9 [cubic-dev-ai[bot]] thread-root-id=4760312931
> > [P2] This exception also applies to callable `ar_map`s, which bypass the level check and are invoked by `image`; the release note should describe an `ar_map` that maps the box rather than one that names it.
> > 
> > ```suggestion
> > its `ar_map` maps that box. A user category that declares no `ob` takes types
> > ```
> > 
> > 4. docs/adr/2026-11-21-a-type-of-its-level.md:81 [cubic-dev-ai[bot]] thread-root-id=4760312946
> > [P2] Mark this ADR as superseded instead of appending the new decision to its `Accepted` status. The current status contradicts the ADR convention and leaves readers with two simultaneously accepted decisions.
> > 
> > 5. discopy/monoidal.py:850 [cubic-dev-ai[bot]] thread-root-id=4760312954
> > [P2] `__setstate__` validates legacy `cat.Ob` generators but discards the upgraded `self.Atom` returned by `cast_wire`, so supported old pickles restore with the wrong generator type. Assign the converted wires back to `self.inside`.
> > 
> > ```suggestion
> >         self.inside = tuple(map(self.cast_wire, self.inside))
> > ```
> > 
> > 6. docs/adr/2026-12-01-types-of-two-levels-never-mix.md:43 [cubic-dev-ai[bot]] thread-root-id=4760312972
> > [P2] This incorrectly says `compact` and `ribbon` types raise when applied to a name or function. Their types inherit the biclosed `Ty.__call__` implementation, so the ADR documents behavior that contradicts the current API; restrict the exception claim to `closed.symmetric` or update the implementation as intended.
> > 
> > ```suggestion
> > A `closed.symmetric` type has no lambda terms of its own and raises when applied to a name or Python function; `compact` and `ribbon` types inherit the biclosed application. Its kappa terms are unchanged.
> > ```
> > 
> > 7. docs/adr/2026-12-01-types-of-two-levels-never-mix.md:24 [cubic-dev-ai[bot]] thread-root-id=4760312982
> > [P3] `every place that cast calls it` is ungrammatical and reverses the intended subject. Change it to `every place that calls it`.
> > 
> > ```suggestion
> > `TypeError` naming both levels on any other, and every place that calls it, so that the
> > ```
> > 
> > 8. docs/adr/2026-12-01-types-of-two-levels-never-mix.md:36 [cubic-dev-ai[bot]] thread-root-id=4760312991
> > [P3] This incorrectly limits the exception to dictionary `ar_map`s; callable `ar_map`s also bypass the missing-level error and can map the box. Say that the exception applies whenever `ar_map` maps the box.
> > 
> > ```suggestion
> > category without the structure of its domain should, unless its `ar_map` maps
> > the box: then the image is given, e.g. a swap sent to a given permutation matrix.
> > ```

- [x] test/closed/monoidal.py:416 a categorial type rejects a monoidal wire
- [ ] changelog.d/amp-strict-levels.changed.md:7 only trees and pickles of two levels stop loading
- [ ] changelog and ADR: the exception is an ar_map that maps the box, callable included
- [ ] docs/adr/2026-11-21-a-type-of-its-level.md:81 status Superseded by
- [ ] discopy/monoidal.py:850 a pickled type upgrades its cat.Ob wires
- [ ] docs/adr/2026-12-01-types-of-two-levels-never-mix.md:43 compact and ribbon lambda terms
- [ ] docs/adr/2026-12-01-types-of-two-levels-never-mix.md:24 every place that calls it
