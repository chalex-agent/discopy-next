# Boxes have locations, and only boxes with disjoint locations interchange

## Context

`monoidal.Diagram` is the free premonoidal category: discolean proves it free and not monoidal.
Yet `interchange`, `normal_form`, `InterchangeEquation`, the `Interchange` steps of
`discopy.rewrite` and the planar match of `CMap` let any two boxes interchange, so the
library had no way to say that two boxes must stay in order, e.g. two prints.

Alexis (toumix) asked on 2026-12-02 for "is_central attribute which says which boxes can be
interchanged, true by default", then whether several runtime wires are what the locations of
the Relational Machine Calculus allow, and ruled on 2026-12-03: "let's start with a set of
locations on each box, cheap to implement and link to the PCM-graded monoidal categories
paper" ([#878](https://github.com/rel-int/discopy-next/pull/878)). That paper is Earnshaw,
Nester and Román, *Monoidal categories graded by partial commutative monoids*
(arXiv:2603.16375): a morphism is graded by a set of locations, and two morphisms tensor only
when their sets are disjoint. With one location shared by every effectful box, this is the
free effectful category of Román and Sobociński (arXiv:2305.06075, Thm 3.14), where that
location is the runtime wire.

## Decision

- A box has `locations`, a frozen set of names, empty by default. A diagram's are the union of
  its boxes', and it `is_central` when it has none. Plumbing has none.
- Two boxes interchange iff their locations are disjoint. `dependencies()` puts every box after
  the earlier boxes that share one of its locations, so foliations and `Layer.merge` keep that
  order, and a layer with several boxes reads left to right, as `to_staircases` does.
- `normal_form` of a diagram with locations places its boxes one at a time, each the leftmost
  that can go next (`Diagram.place`). The interchange rewriting of Delpeuch and Vicary is not
  confluent once interchanges are forbidden, and placing gives its normal form when every box
  is central and the diagram is boundary-connected.
- Equality stays on the nose, and counts the locations. A tree and a `repr` show them only
  when there are some.
- A hypergraph and a map keep their boxes in a list. A map compares that list on the nose, and
  a hypergraph's graph, which its equality checks up to isomorphism, links each box to the
  next one with the same location, so the isomorphism keeps their order: the runtime wire,
  threaded as edges. A hypergraph with locations is compared by isomorphism, not by its
  boundary-rooted canonical form.

## Consequences

- Nothing changes for a diagram whose boxes have no locations.
- From `symmetric` up, the property matrix draws no box with locations: laws such as
  bifunctoriality and the naturality of the swap quantify over any two boxes, so they would
  need weakening first.
- A functor is not checked to send boxes with disjoint locations to arrows that interchange:
  its codomain says whether they do.
- A location orders the boxes on it in time, as a runtime does. A location that carries data,
  whose wires never swap with each other, is a different feature, not decided here.

## Status

Accepted, 2026-12-03. [#878](https://github.com/rel-int/discopy-next/pull/878) carries it out.
