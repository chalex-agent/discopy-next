# 13. Terms are drawn as Boltzmann shapes, typed from the boundary

## Context

`cat.Arrow.search` drew a term by choosing a rule uniformly, its premises in turn, until a
`FUEL` of three levels ran out. With a dozen rules, almost every node had children, so terms
filled the three levels and their size was set by the fuel, not by a law; the rate of a rule
depended on its depth. A Boltzmann sampler tuned per law on the typed species of derivations
(rel-int/wiki `content/joseph/synthetic`) caught a few more broken laws, at hours of tuning per
change of a signature. Measured on the `pr` budget, a sampler of untyped shapes typed afterwards
(rel-int/wiki `content/joseph/proptest`) caught as many as discopy's own search, 270 of 283
broken laws on average over three seeds, in the same time, with nothing tuned ahead.

## Decision

A term of a free category is drawn in two passes. Its shape, a tree of rules with a child per
morphism premise and generators as its other leaves, is drawn from the Boltzmann law of the
species `T = leaf + Σ_r r · T^(arity r)`, by `discopy.species`, with a second leaf `wiring`,
as likely as a generator, for a category with a combinatorial representation, drawn from its
`quotient_strategy`: a simply generated species,
tuned in closed form to a mean number of generators and rules, `testable.SIZE`. Then
`Arrow.derive` types the shape from the boundary: a rule binds what its conclusion shares with
the goal, draws its other variables and derives its premises from its children; a conclusion
that misses the goal is composed with a generator on each side.

## Consequences

- No choice depends on the boundary: the rate of each rule in a term is a closed-form number per
  class, the same for every law.
- There is no rejection: a free category has a generator between any two objects.
- Derivations and wirings are one species, their sum: a wiring can sit at any depth of a
  derivation, and no category chooses between the two at the root any more.
- What no derivation can reach, a structural box that no rule derives, e.g. `!L*` or the
  hypergraph of a curry, is witnessed by `proptest/corpus/` instead.
- The size of terms has a geometric tail rather than a hard bound; a shape past
  `species.CAP` classes ends.
- `discopy.species` holds only what the search needs: polynomial species, their generating
  function and their sampler. The full library, with labelled and unlabelled constructions,
  multiparametric tuning and the oracle, stays on the wiki.

## Status

Accepted, 2026-11-30, on the branch `claude/boltzmann-proptest`.
