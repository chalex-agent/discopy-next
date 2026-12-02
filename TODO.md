> Review round 3, daydream6728 on ee4fea1e (verbatim):
>
> > - CMonCategory is introduced but its instances are broken.
> > - oplus is introduced but not within any abc class. the main point of this session is to introduce RigCategory (the bimonoidal structure, not enrichment), but its nowhere to be found here.
> > - what purposes does "datatype" serve? for now make it adhere to the theory as closely as possible rather than trying to bring idiosyncracies from #740. in fact, keep polynomials and datatypes out of this PR for now. focus on the above point, we'll come back to it in later phases

- [WIP] @T-8b7f6b9f-2026-12-02 14:32 polynomial and Datatype out of this PR: module, tests, docs, changelog, ADR
- [ ] CMonCategory instances that break its laws: path.Matrix
- [ ] abc.RigCategory: additive() and multiplicative() views, oplus written |, distributors, annihilators, laws
- [ ] a first RigCategory instance whose subclasses all satisfy it
- [ ] ADR, changelog, ABC.lean, next-checks
