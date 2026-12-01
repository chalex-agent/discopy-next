> > deprecated `markov.Diagram.merge` relies on it.
>
> i think it's fine to make a breaking change for this one, it was too much of a hack let's hope nobody ever relied on it

- [WIP] @T-0729b388-2026-12-01 16:30 Ty.cast_ty reads a type of a level below only: a box, a diagram, a hypergraph or a map refuses a type of a level neither above nor below its own, as the tensor of the two types does
- [WIP] @T-0729b388-2026-12-01 16:30 Remove the deprecated markov.Diagram.merge, which relied on the cast between markov and comarkov types
- [WIP] @T-0729b388-2026-12-01 16:30 Update the tests that pinned the old behaviour, the decision record and the changelog
