# Terms are drawn as Boltzmann shapes, typed from the boundary

## Context

The property matrix checks each law on terms its strategies draw, and a law that holds on them
says no more than they reach. A search that chooses a rule uniformly at each node and stops at a
fixed depth draws terms whose size is set by the depth, not by a law, and in which the rate of a
rule depends on where it sits. A law that only a rare rule refutes is then caught by chance, and
the cost of a cell is bounded only by the depth. Drawing from the exact Boltzmann law of the
typed derivations would fix the rates, but its species has a sort for every pair of objects,
and tuning it is far costlier than the suite it serves.

## Decision

A term of a free category is drawn in two passes. Its shape forgets its types: a tree whose
nodes are rules, each with a child per morphism premise, and whose leaves are generators and,
for a category with a combinatorial representation, wirings drawn from its
`quotient_strategy`. The shapes are the species `T = leaf + wiring + Σ_r r · T^(arity r)` of
`discopy.species`, simply generated, so that its Boltzmann law is a Galton-Watson tree, tuned in
closed form to a mean number of leaves and rules, `testable.SIZE`; a wiring is as likely as a
generator. Then `Arrow.derive` types the shape from the boundary: a rule binds what its
conclusion shares with the goal, draws its other variables and derives its premises from its
children, and a conclusion that misses the goal is composed with a generator on each side.

## Consequences

- No choice depends on the boundary: the rate of each rule in a term is a closed-form number
  for its class, the same in every law.
- There is no rejection: a free category has a generator between any two objects.
- Derivations and wirings are one species, their sum: a wiring sits at any depth of a
  derivation.
- The size of a term has a geometric tail rather than a bound; a shape past `species.CAP`
  classes ends.
- What no derivation reaches, a structural box that no rule derives, e.g. `!L*` or the
  hypergraph of a curry, is witnessed by `proptest/corpus/`.
- `discopy.species` holds what the search needs: polynomial species, read in any `abc.Rig`, their
  normal form, their generating function and their Boltzmann sampler.

## Status

Accepted, 2026-11-30.
