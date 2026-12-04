> cubic-dev-ai review of 07e630d6 (https://github.com/rel-int/discopy-next/pull/924#pullrequestreview-6181099093):
>
> > [P2] `ordered()` is not invariant under sliding when two unvisited states have equal keys, because `min` falls back to the current state order. Add a deterministic tie-breaker so `canonical_form()` produces equal results for these sliding-equivalent feedback terms.

- [x] FeedbackTerm.ordered breaks ties between unreached states by the diagram, not by the order of the state
