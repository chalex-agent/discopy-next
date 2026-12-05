> oh damn ok then int of streams and streams of int are very different...
>
> anyway i think the paper needs a lot of work to be convincing: i don’t want to assume that compact semicategory have pairs as objects, only that they come with two faithful semifunctors from the positive and negative sides, then the pairs should come out as a theorem not a definition (the same way every compact category embeds in its int construction)
>
> this means we need a definition of monoidal semicategory which is very tricky because without identity there is no way to define pentagons, but there could be a way to go via a definition of premonoidal semicategory which is what i suggested here 
>
> https://math.stackexchange.com/questions/3730269/are-monoidal-semi-categories-well-defined
>
> also the paper should show the two key equations as diagrams: cup-sliding and cap-sliding which together give the full feedback sliding

- [x] Lean: in a compact semicategory, cup-sliding and cap-sliding give the sliding of the feedback, with no use of the sliding law of the positive category
- [WIP] @T-7ee1c600-b1f1-421f-81b6-4dd90f98bb27-2026-12-05 13:57 Lean: strict premonoidal and monoidal semicategories, whiskering by objects in place of tensoring with identities; a strict premonoidal category is one
- [ ] Lean: a compact semicategory without pairs, a strict monoidal semicategory with two faithful semifunctors, and the pairs as a theorem: its morphisms between tensors of a positive and a negative object are a `CompactSemicategory`
- [ ] Statements, Audit, README, changelog fragment, checks
- [WIP] @T-7ee1c600-b1f1-421f-81b6-4dd90f98bb27-2026-12-05 14:03 Lean: every pair of objects of the terms has an identity, so the free compact semicategory is a category
